//! Transport-independent LSP request handling.
//!
//! Dispatch handles short requests immediately and returns a verification job for the host to run.
//! Both hosts report the result through the same session.

use std::sync::Arc;

use lsp_server::{ErrorCode, Message, Notification, Request, RequestId, Response};
use lsp_types::{
    InitializeParams, ServerCapabilities, TextDocumentSyncCapability, TextDocumentSyncKind,
    VersionedTextDocumentIdentifier,
};
use serde::Deserialize;
use serde_json::{Value, json};

use super::LspServer;
use crate::{
    ast::FileId, driver::commands::verify::VerifyCommand, servers::ServerError,
    version::caesar_semver_version,
};

pub enum SessionState {
    /// The CLI provides options at startup.
    /// Embedded hosts provide them during initialization.
    Starting(Option<Box<VerifyCommand>>),
    Running(Arc<VerifyCommand>),
    Shutdown,
}

pub struct Verification {
    pub id: RequestId,
    pub file_id: FileId,
    pub options: Arc<VerifyCommand>,
}

#[derive(Deserialize)]
struct VerifyParams {
    text_document: VersionedTextDocumentIdentifier,
}

impl LspServer {
    pub fn new(
        options: Option<VerifyCommand>,
        send: impl Fn(Message) -> Result<(), ServerError> + Send + 'static,
    ) -> Self {
        Self {
            state: SessionState::Starting(options.map(Box::new)),
            files: Default::default(),
            outgoing: Box::new(send),
            file_statuses: Default::default(),
        }
    }

    pub fn send(&self, message: impl Into<Message>) -> Result<(), ServerError> {
        (self.outgoing)(message.into())
    }

    /// Process a message with exclusive access to the document state.
    pub fn dispatch(&mut self, message: Message) -> Result<Option<Verification>, ServerError> {
        match message {
            Message::Request(request) => return self.request(request),
            Message::Notification(notification)
                if matches!(self.state, SessionState::Running(_)) =>
            {
                if notification.method == "initialized" {
                    self.send(Notification::new(
                        "custom/caesarReady".to_owned(),
                        json!({ "version": caesar_semver_version() }),
                    ))?;
                } else {
                    self.handle_notification(notification)?;
                }
            }
            _ => {}
        }
        Ok(None)
    }

    fn request(&mut self, request: Request) -> Result<Option<Verification>, ServerError> {
        let Request { id, method, params } = request;
        let error = |code: ErrorCode, message: &str| {
            Response::new_err(id.clone(), code as i32, message.to_owned())
        };
        let response = match (&mut self.state, method.as_str()) {
            (SessionState::Starting(source), "initialize") => {
                match Self::initialize(source, params) {
                    Ok((options, result)) => {
                        self.state = SessionState::Running(Arc::new(options));
                        Response::new_ok(id, result)
                    }
                    Err(err) => error(ErrorCode::InvalidParams, &err.to_string()),
                }
            }
            (SessionState::Starting(_), _) => {
                error(ErrorCode::ServerNotInitialized, "Expected initialize")
            }
            (SessionState::Shutdown, _) => error(ErrorCode::InvalidRequest, "Server has shut down"),
            (SessionState::Running(_), "initialize") => {
                error(ErrorCode::InvalidRequest, "Already initialized")
            }
            (SessionState::Running(_), "shutdown") => {
                self.state = SessionState::Shutdown;
                Response::new_ok(id, Value::Null)
            }
            (SessionState::Running(_), "textDocument/hover") => {
                match serde_json::from_value(params) {
                    Ok(params) => Response::new_ok(id, self.hover(params)),
                    Err(err) => error(ErrorCode::InvalidParams, &err.to_string()),
                }
            }
            (SessionState::Running(options), "custom/verify") => {
                let options = options.clone();
                let params = match serde_json::from_value::<VerifyParams>(params) {
                    Ok(params) => params,
                    Err(err) => {
                        self.send(error(ErrorCode::InvalidParams, &err.to_string()))?;
                        return Ok(None);
                    }
                };
                let Some(file_id) = self.file_id(params.text_document) else {
                    self.send(error(
                        ErrorCode::ContentModified,
                        "Unknown document version",
                    ))?;
                    return Ok(None);
                };
                self.clear_reported_file_state(file_id)?;
                return Ok(Some(Verification {
                    id,
                    file_id,
                    options,
                }));
            }
            _ => error(ErrorCode::MethodNotFound, &method),
        };
        self.send(response)?;
        Ok(None)
    }

    fn initialize(
        source: &mut Option<Box<VerifyCommand>>,
        params: Value,
    ) -> Result<(VerifyCommand, Value), ServerError> {
        let params: InitializeParams = serde_json::from_value(params)?;
        let mut result = json!({ "caesarVersion": caesar_semver_version() });
        let init = params.initialization_options.unwrap_or_default();
        if let Some(version) = init["vscodeExtensionVersion"].as_str() {
            tracing::info!("initializing with VSCode extension {version}");
        }
        let mut options = match source.take() {
            Some(options) => *options,
            None => super::embedded::initialize(init, &mut result)?,
        };
        let lsp = &mut options.lsp_options;
        lsp.language_server = true;
        result["capabilities"] = json!(ServerCapabilities {
            text_document_sync: Some(TextDocumentSyncCapability::Kind(TextDocumentSyncKind::FULL)),
            hover_provider: (lsp.explain_vc || lsp.explain_core_vc).then_some(true.into()),
            ..ServerCapabilities::default()
        });
        Ok((options, result))
    }
}
