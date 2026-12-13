use std::process::ExitCode;

use crate::{driver::commands::verify::VerifyCommand, servers::run_lsp_server};

/// Run the language server on standard input and output.
pub async fn run_lsp_command(options: VerifyCommand) -> ExitCode {
    match run_lsp_server(options).await {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("Caesar language server failed: {err}");
            ExitCode::FAILURE
        }
    }
}
