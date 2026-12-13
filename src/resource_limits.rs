//! Execute something, but with a timeout and a memory limit.

use std::{
    future::{Future, pending},
    sync::{Arc, Mutex},
    thread,
    time::{Duration, Instant},
};

use crossbeam_channel::{Receiver, Sender, bounded};
use crossbeam_utils::atomic::AtomicCell;
use memory_stats::memory_stats;
use thiserror::Error;
use tokio::time::{MissedTickBehavior, error::Elapsed, interval, timeout};
use tracing::error;

/// A memory size in bytes, with constructors to handle units.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct MemorySize(usize);

impl MemorySize {
    pub fn bytes(bytes: usize) -> Self {
        MemorySize(bytes)
    }

    pub fn megabytes(mb: usize) -> Self {
        MemorySize(mb * 1024 * 1024)
    }

    pub fn as_megabytes(&self) -> usize {
        self.0 / 1024 / 1024
    }
}

const CHECK_MEM_USAGE_INTERVAL: Duration = Duration::from_millis(20);
pub const HARD_TIMEOUT_SLACK: Duration = Duration::from_millis(500);

/// A timeout or an out-of-memory condition.
#[derive(Debug, Clone, Copy, Error, PartialEq, Eq)]
#[repr(u8)]
pub enum LimitError {
    #[error("timeout")]
    Timeout,
    #[error("out of memory")]
    Oom,
    #[error("interrupted")]
    Interrupted,
}

/// Run `fut` with timeout and memory monitoring.
///
/// `fut` gets a [`LimitsRef`] and is expected to check it periodically.
/// If it does not stop in time, the outer hard timeout returns
/// [`LimitError::Timeout`].
pub async fn await_with_resource_limits<T, F>(
    limits_ref: LimitsRef,
    fut: impl FnOnce(LimitsRef) -> F,
) -> Result<T, LimitError>
where
    T: Unpin,
    F: Future<Output = T>,
{
    limits_ref.check_limits()?;
    let fut = fut(limits_ref.clone());
    let res = match limits_ref.time_left() {
        Some(duration) => {
            let hard_duration = duration + HARD_TIMEOUT_SLACK;
            with_memory_limit(limits_ref.memory_limit(), async {
                timeout(hard_duration, fut)
                    .await
                    .map_err(|_: Elapsed| LimitError::Timeout)
            })
            .await
        }
        None => with_memory_limit(limits_ref.memory_limit(), async { Ok(fut.await) }).await,
    };
    if let Err(err) = res {
        limits_ref.set_error(err);
    }
    res
}

async fn with_memory_limit<T>(
    mem_limit: Option<MemorySize>,
    fut: impl Future<Output = Result<T, LimitError>>,
) -> Result<T, LimitError> {
    match mem_limit {
        Some(mem_limit) => {
            tokio::select! {
                _ = wait_for_oom(mem_limit) => Err(LimitError::Oom),
                res = fut => res,
            }
        }
        None => fut.await,
    }
}

async fn wait_for_oom(mem_limit: MemorySize) {
    let mut interval = interval(CHECK_MEM_USAGE_INTERVAL);
    interval.set_missed_tick_behavior(MissedTickBehavior::Skip);
    loop {
        interval.tick().await;
        let memory_stats_res = memory_stats();
        match memory_stats_res {
            Some(memory_stats) => {
                let current_usage = MemorySize::bytes(memory_stats.physical_mem);
                if current_usage > mem_limit {
                    return;
                }
            }
            None => {
                error!(
                    "Could not read process memory usage. Memory limit checking is disabled for this run."
                );
                pending().await // do not terminate this function
            }
        }
    }
}

/// Shared view of the current resource limits.
#[derive(Debug, Clone)]
pub struct LimitsRef(Arc<LimitsRefData>);

#[derive(Debug)]
struct LimitsRefData {
    state: AtomicCell<Result<(), LimitError>>,
    subscribers: Mutex<Vec<Sender<LimitError>>>,
    timeout: Option<Instant>,
    memory: Option<MemorySize>,
}

const _: () = assert!(AtomicCell::<Result<(), LimitError>>::is_lock_free());

impl LimitsRefData {
    fn error(&self) -> Option<LimitError> {
        self.state.load().err()
    }

    fn subscribe(&self) -> (Sender<LimitError>, Receiver<LimitError>) {
        let (sender, receiver) = bounded(1);
        let mut subscribers = self.subscribers.lock().unwrap();
        if let Some(err) = self.error() {
            let _ = sender.send(err);
        } else {
            subscribers.push(sender.clone());
        }
        (sender, receiver)
    }

    fn unsubscribe(&self, sender: &Sender<LimitError>) {
        let mut subscribers = self.subscribers.lock().unwrap();
        subscribers.retain(|entry| !entry.same_channel(sender));
    }

    fn set_error(&self, err: LimitError) -> LimitError {
        let prev = self.state.compare_exchange(Ok(()), Err(err));
        if prev.is_ok() {
            let mut subscribers = self.subscribers.lock().unwrap();
            // sending and cleanup
            subscribers.retain(|sender| sender.send(err).is_ok());
            err
        } else {
            self.error().unwrap()
        }
    }

    #[cfg(test)]
    fn subscriber_count(&self) -> usize {
        self.subscribers.lock().unwrap().len()
    }
}

impl LimitsRef {
    pub fn new(timeout: Option<Instant>, memory: Option<MemorySize>) -> Self {
        LimitsRef(Arc::new(LimitsRefData {
            state: AtomicCell::new(Ok(())),
            subscribers: Mutex::new(Vec::new()),
            timeout,
            memory,
        }))
    }

    /// Check whether work should stop.
    pub fn check_limits(&self) -> Result<(), LimitError> {
        // The hard-timeout path records `Timeout` in the stop token.
        if let Some(err) = self.0.error() {
            return Err(err);
        }
        if let Some(timeout) = self.0.timeout
            && Instant::now() >= timeout
        {
            return Err(self.0.set_error(LimitError::Timeout));
        }
        Ok(())
    }

    /// Return the stop reason, defaulting to `Interrupted`.
    pub fn interrupted_error(&self) -> LimitError {
        self.check_limits().err().unwrap_or(LimitError::Interrupted)
    }

    /// Cancel the current work explicitly.
    pub fn cancel(&self) {
        self.set_error(LimitError::Interrupted);
    }

    /// Subscribe to published stop events.
    #[cfg(test)]
    pub fn subscribe_to_stop(&self) -> Receiver<LimitError> {
        let (_, receiver) = self.0.subscribe();
        receiver
    }

    /// Run blocking work with an interrupt handler for cancellation and resource limits.
    ///
    /// The handler can borrow from the caller and is always joined before returning.
    /// On single-threaded WebAssembly the operation must poll its own deadline.
    /// The host can terminate the worker if the operation does not return.
    pub fn run_interruptibly<T>(
        &self,
        on_stop: impl FnOnce() + Send,
        run: impl FnOnce() -> T,
    ) -> Result<T, LimitError> {
        self.check_limits()?;
        if cfg!(target_os = "emscripten") {
            return Ok(run());
        }

        Ok(thread::scope(|scope| {
            let (done_sender, done_receiver) = bounded::<()>(0);
            let (stop_sender, stop_receiver) = self.0.subscribe();
            scope.spawn(move || {
                let stopped = self.check_limits().is_err()
                    || crossbeam_channel::select! {
                        recv(done_receiver) -> _ => false,
                        recv(stop_receiver) -> _ => true,
                    };
                self.0.unsubscribe(&stop_sender);
                if stopped {
                    on_stop();
                }
            });
            // dropping the sender also wakes the watcher if run unwinds
            let result = run();
            drop(done_sender);
            result
        }))
    }

    /// Return the remaining timeout, or `None` if there is none.
    pub fn time_left(&self) -> Option<Duration> {
        let timeout = self.0.timeout?;
        Some(
            timeout
                .checked_duration_since(Instant::now())
                .unwrap_or_default(),
        )
    }

    /// Return the smaller of the remaining time and the local cap, with `None` meaning unlimited.
    pub fn time_left_with_cap(&self, cap: Option<Duration>) -> Option<Duration> {
        match (self.time_left(), cap) {
            (Some(remaining), Some(cap)) => Some(remaining.min(cap)),
            (remaining, cap) => remaining.or(cap),
        }
    }

    /// Return the configured memory limit.
    pub fn memory_limit(&self) -> Option<MemorySize> {
        self.0.memory
    }

    /// Sets an error. Will only store the first error, any subsequent errors
    /// are discarded.
    fn set_error(&self, err: LimitError) {
        let _ = self.0.set_error(err);
    }
}

#[cfg(test)]
mod tests {
    use std::{
        sync::{
            Arc, Barrier,
            atomic::{AtomicBool, Ordering},
        },
        thread,
    };

    use super::{LimitError, LimitsRef};

    #[test]
    fn cancel_notifies_subscribers() {
        let limits_ref = LimitsRef::new(None, None);
        let barrier = Arc::new(Barrier::new(2));
        let stop_receiver = limits_ref.subscribe_to_stop();

        thread::scope(|scope| {
            let spawned_barrier = barrier.clone();
            scope.spawn(move || {
                spawned_barrier.wait();
                stop_receiver.recv().unwrap()
            });

            barrier.wait();
            limits_ref.cancel();
        });

        assert_eq!(limits_ref.check_limits(), Err(LimitError::Interrupted));
    }

    #[test]
    fn done_does_not_trigger_stop_handler() {
        let limits_ref = LimitsRef::new(None, None);
        let stopped = AtomicBool::new(false);
        let result = limits_ref.run_interruptibly(|| stopped.store(true, Ordering::SeqCst), || 42);

        assert_eq!(result, Ok(42));
        assert!(!stopped.load(Ordering::SeqCst));
        assert_eq!(limits_ref.0.subscriber_count(), 0);
    }

    #[test]
    fn cancellation_interrupts_blocking_work() {
        let limits = LimitsRef::new(None, None);
        let (interrupt, wait) = crossbeam_channel::bounded(1);
        limits
            .run_interruptibly(
                || interrupt.send(()).unwrap(),
                || {
                    limits.cancel();
                    wait.recv_timeout(std::time::Duration::from_secs(5))
                        .unwrap();
                },
            )
            .unwrap();
        assert_eq!(limits.0.subscriber_count(), 0);
        assert_eq!(limits.check_limits(), Err(LimitError::Interrupted));
    }

    #[test]
    fn already_cancelled_work_never_starts() {
        let limits = LimitsRef::new(None, None);
        limits.cancel();
        let result: Result<(), _> = limits.run_interruptibly(|| panic!(), || panic!());
        assert_eq!(result, Err(LimitError::Interrupted));
    }
}
