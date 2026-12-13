//! Standard I/O transport and scheduling for the native language server.

use std::{
    collections::VecDeque,
    sync::{Arc, Mutex},
};

use crossbeam_channel::{bounded, select};
use lsp_server::{Connection, Message};

use super::LspServer;
use crate::{
    driver::commands::verify::{VerifyCommand, make_limits_ref, verify_files_with_limits},
    servers::{ServerError, SharedServer},
};

/// Run Caesar's LSP session until the client exits or closes the input stream.
pub async fn run_lsp_server(options: VerifyCommand) -> Result<(), ServerError> {
    let (connection, _io_threads) = Connection::stdio();
    let sender = connection.sender;
    let receiver = connection.receiver;
    let server = Arc::new(Mutex::new(LspServer::new(Some(options), move |message| {
        Ok(sender.send(message)?)
    })));
    let mut pending = VecDeque::new();

    while let Some(message) = pending.pop_front().or_else(|| receiver.recv().ok()) {
        if is_exit(&message) {
            break;
        }
        let Some(job) = server.lock().unwrap().dispatch(message)? else {
            continue;
        };

        let limits = make_limits_ref(&job.options);
        let task_limits = limits.clone();
        let shared: SharedServer = server.clone();
        let options = job.options.clone();
        let (busy, finished) = bounded::<()>(0);
        let task = tokio::spawn(async move {
            let result =
                verify_files_with_limits(&options, &shared, vec![job.file_id], task_limits).await;
            // wake the dispatcher on completion, including when the task unwinds
            drop(busy);
            result
        });

        // replay edits in order as soon as the verifier releases its document
        loop {
            select! {
                recv(finished) -> _ => break,
                recv(receiver) -> message => {
                    let Ok(message) = message else {
                        limits.cancel();
                        break;
                    };
                    let interrupt = match &message {
                        Message::Request(r) => matches!(r.method.as_str(), "custom/verify" | "shutdown"),
                        _ => is_exit(&message),
                    };
                    pending.push_back(message);
                    if interrupt {
                        limits.cancel();
                        break;
                    }
                }
            }
        }
        let result = task.await?;
        server.lock().unwrap().finish_verification(job, result)?;
    }
    Ok(())
}

fn is_exit(message: &Message) -> bool {
    matches!(message, Message::Notification(notification) if notification.method == "exit")
}
