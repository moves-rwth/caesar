//! Synchronous execution for hosts that supply their own message transport.

use std::time::Instant;

use clap::{CommandFactory, FromArgMatches, Parser, parser::ValueSource};
use lsp_server::Message;
use serde_json::Value;

use super::LspServer;
use crate::{
    driver::commands::verify::{VerifyCommand, verify_files_sync},
    resource_limits::{HARD_TIMEOUT_SLACK, LimitsRef},
    servers::ServerError,
};

/// An in-process language server that synchronously handles one LSP message at a time.
///
/// Pass Caesar's verification arguments as a list of strings in `initializationOptions.args`.
/// The host is responsible for interrupting unresponsive calls and enforcing a hard memory limit.
pub struct LanguageServer {
    server: LspServer,
}

impl LanguageServer {
    /// Create a server that sends responses and notifications to `send`.
    pub fn new(send: impl Fn(Message) -> Result<(), ServerError> + Send + 'static) -> Self {
        Self {
            server: LspServer::new(None, send),
        }
    }

    /// Process one decoded LSP message, including any requested verification.
    pub fn handle_message(&mut self, message: Message) -> Result<(), ServerError> {
        if let Some(job) = self.server.dispatch(message)? {
            let deadline = Instant::now() + job.options.rlimit_options.timeout();
            let limits = LimitsRef::new(Some(deadline), None);
            let result = verify_files_sync(&job.options, limits, &mut self.server, &[job.file_id]);
            self.server.finish_verification(job, result)?;
        }
        Ok(())
    }
}

/// Parse the same options as `caesar lsp`, without process and filesystem features.
pub fn initialize(init: Value, result: &mut Value) -> Result<VerifyCommand, ServerError> {
    #[derive(Parser)]
    #[command(name = "caesar lsp", no_binary_name = true)]
    struct Options {
        #[command(flatten)]
        verify: VerifyCommand,
    }

    let args: Vec<String> = match init.get("args") {
        Some(args) => serde_json::from_value(args.clone())?,
        None => Vec::new(),
    };
    let matches = Options::command().try_get_matches_from(args)?;
    if matches.value_source("mem_limit") == Some(ValueSource::CommandLine) {
        return Err("The --mem option requires the desktop memory monitor.".into());
    }
    let options = Options::from_arg_matches(&matches)?.verify;
    if options.model_checking_options.run_storm.is_some()
        || options.model_checking_options.jani_dir.is_some()
        || options.debug_options.smt_dir.is_some()
        || options.debug_options.z3_trace
        || !options.input_options.files.is_empty()
    {
        return Err("File arguments, file output and Storm require desktop Caesar.".into());
    }
    // the host enforces the hard deadline even if verification stops responding
    let timeout_ms = options.rlimit_options.timeout().as_millis() + HARD_TIMEOUT_SLACK.as_millis();
    result["caesarTimeoutMs"] = i32::try_from(timeout_ms)
        .map_err(|_| "The timeout exceeds the host's timer range.")?
        .into();
    Ok(options)
}
