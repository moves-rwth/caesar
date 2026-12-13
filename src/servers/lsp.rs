use std::{
    cmp::Reverse,
    collections::HashMap,
    fmt::Write,
    ops::Deref,
    sync::{Arc, Mutex},
};

use ariadne::ReportKind;
use itertools::Itertools;
use lsp_server::{ErrorCode, Message, Response};
use lsp_types::{
    DidChangeTextDocumentParams, DidCloseTextDocumentParams, DidOpenTextDocumentParams, Hover,
    HoverContents, MarkupContent, MarkupKind, Range, TextDocumentItem, TextDocumentPositionParams,
    VersionedTextDocumentIdentifier,
};
use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::{
    ast::{DeclKind, Diagnostic, FileId, Files, SourceFilePath, StoredFile},
    driver::{
        error::CaesarError,
        front::SourceUnit,
        item::{Item, SourceUnitName},
        smt_proof::SmtVcProveResult,
    },
    proof_rules::calculus::ProcSoundness,
    resource_limits::LimitError,
    servers::{FileStatus, FileStatusType},
    smt::translate_exprs::TranslateExprs,
    vc::explain::VcExplanation,
};

use super::{Server, ServerError, VerifyStatus, unless_fatal_error};

mod embedded;
mod protocol;
mod stdio;

pub use embedded::LanguageServer;
use protocol::{SessionState, Verification};
pub use stdio::run_lsp_server;

#[derive(Debug, Serialize, Deserialize)]
struct DocumentVerifyStatusUpdate {
    document: VersionedTextDocumentIdentifier,
    status_type: FileStatusType,
    verify_statuses: Vec<(lsp_types::Range, VerifyStatus)>,
    status_counts: Vec<(VerifyStatus, usize)>,
}

type InlineExplanation<'a> = (Range, bool, &'a [(String, String)]);

#[derive(Serialize)]
struct ComputedPreUpdate<'a> {
    document: VersionedTextDocumentIdentifier,
    pres: Vec<InlineExplanation<'a>>,
}

/// Document state and verifier output for one LSP session.
struct LspServer {
    state: SessionState,
    files: Arc<Mutex<Files>>,
    outgoing: Box<dyn Fn(Message) -> Result<(), ServerError> + Send>,
    file_statuses: HashMap<FileId, FileStatus>,
}

impl LspServer {
    const HEYVL_LANGUAGE_IDENTIFIER: &'static str = "heyvl";

    fn handle_notification(
        &mut self,
        notification: lsp_server::Notification,
    ) -> Result<(), ServerError> {
        match notification.method.as_str() {
            "textDocument/didOpen" => {
                let params: DidOpenTextDocumentParams =
                    notification.extract("textDocument/didOpen")?;
                self.update_text_document(params.text_document)?;
            }
            "textDocument/didChange" => {
                let params: DidChangeTextDocumentParams =
                    notification.extract("textDocument/didChange")?;
                // we request full document synchronization
                let Some(latest) = params.content_changes.into_iter().next_back() else {
                    return Ok(());
                };
                let text_document = TextDocumentItem {
                    uri: params.text_document.uri,
                    language_id: Self::HEYVL_LANGUAGE_IDENTIFIER.to_owned(),
                    version: params.text_document.version,
                    text: latest.text,
                };
                self.update_text_document(text_document)?;
            }
            "textDocument/didClose" => {
                let params: DidCloseTextDocumentParams =
                    notification.extract("textDocument/didClose")?;

                let file_id = self
                    .files
                    .lock()
                    .unwrap()
                    .find_uri(params.text_document)
                    .map(|file| file.id);
                if let Some(file_id) = file_id {
                    self.clear_reported_file_state(file_id)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn update_text_document(&mut self, document: TextDocumentItem) -> Result<(), ServerError> {
        if document.language_id != Self::HEYVL_LANGUAGE_IDENTIFIER {
            return Ok(());
        }
        let document_id = VersionedTextDocumentIdentifier {
            uri: document.uri,
            version: document.version,
        };
        // the file id survives edits, but results and source spans belong to one version
        let file_id = self
            .files
            .lock()
            .unwrap()
            .add_or_update_uri(document_id, document.text)
            .id;
        self.clear_reported_file_state(file_id)
    }

    fn publish_diagnostics(&mut self) -> Result<(), ServerError> {
        let files = self.files.lock().unwrap();
        let diags_by_document = self.file_statuses.iter().flat_map(|(file_id, status)| {
            let diags = &status.diagnostics;
            let document_id = files.get(*file_id).unwrap().path.to_lsp_identifier()?;
            Some((document_id, diags))
        });
        for (document_id, diagnostics) in diags_by_document {
            let diagnostics = diagnostics
                .iter()
                .map(|diag| diag.as_lsp_diagnostic(&files).unwrap().1)
                .collect();
            let params = lsp_types::PublishDiagnosticsParams {
                uri: document_id.uri,
                diagnostics,
                version: Some(document_id.version),
            };
            let notification = lsp_server::Notification::new(
                "textDocument/publishDiagnostics".to_string(),
                params,
            );
            self.send(notification)?;
        }
        Ok(())
    }

    fn publish_explanations(&self) -> Result<(), ServerError> {
        let files = self.files.lock().unwrap();
        for (file_id, status) in &self.file_statuses {
            let Some(document) = files.get(*file_id).unwrap().path.to_lsp_identifier() else {
                continue;
            };
            let pres = status
                .vc_explanations
                .iter()
                .map(|(range, e)| (*range, e.is_block, e.inline_steps()))
                .collect();
            let params = ComputedPreUpdate { document, pres };
            let notification =
                lsp_server::Notification::new("custom/computedPre".to_string(), params);
            self.send(notification)?;
        }
        Ok(())
    }

    fn hover(&self, params: TextDocumentPositionParams) -> Option<Hover> {
        let files = self.files.lock().unwrap();
        let file = files.find_uri(params.text_document)?;
        let status = self.file_statuses.get(&file.id)?;
        let position = params.position;
        let line = file.source.lines().nth(position.line as usize)?;
        if line.trim().is_empty() {
            return None;
        }

        // the innermost range starts last and, for equal starts, ends first
        let (range, explanation) = status
            .vc_explanations
            .iter()
            .filter(|(range, _)| (range.start..range.end).contains(&position))
            .min_by_key(|(range, _)| (Reverse(range.start), range.end))?;

        let mut value = String::from(if explanation.is_block {
            "**VC at block exit**"
        } else {
            "**VC before this statement**"
        });
        let steps = explanation.hover_steps();
        if steps.len() > 1 {
            value.push_str(" ↑");
        }
        for step in steps {
            write!(value, "\n\n```heyvl\n{step}\n```").unwrap();
        }
        Some(Hover {
            range: Some(*range),
            contents: HoverContents::Markup(MarkupContent {
                kind: MarkupKind::Markdown,
                value,
            }),
        })
    }

    fn publish_document_statuses(&self) -> Result<(), ServerError> {
        let files = self.files.lock().unwrap();

        let statuses_by_document = self
            .file_statuses
            .iter()
            .flat_map(|(file_id, file_status)| {
                let document_id = files.get(*file_id).unwrap().path.to_lsp_identifier()?;
                Some((
                    document_id,
                    file_status.status_type,
                    file_status
                        .verify_statuses
                        .iter_spans()
                        .flat_map(|(span, status)| {
                            let (_, range) = span.to_lsp(&files)?;
                            Some((range, status))
                        })
                        .collect_vec(),
                ))
            });

        for (document_id, file_status_type, verify_statuses) in statuses_by_document {
            let status_counts = verify_statuses
                .iter()
                .counts_by(|(_, status)| *status)
                .iter()
                .map(|(status, count)| (*status, *count))
                .collect_vec();

            let params = DocumentVerifyStatusUpdate {
                document: document_id,
                status_type: file_status_type,

                verify_statuses,
                status_counts,
            };
            let notification =
                lsp_server::Notification::new("custom/documentStatus".to_string(), params);
            self.send(notification)?;
        }
        Ok(())
    }

    /// Convert `VerifyResult::Todo` and `VerifyResult::Verifying` statuses to `VerifyResult::Timeout`, send the results to the client and emit diagnostics for them.
    fn handle_timeout_for_results(&mut self) -> Result<(), ServerError> {
        let mut diagnostics: Vec<Diagnostic> = Vec::new();

        // Transform results and collect diagnostics for timed out procedures
        for (name, status) in self
            .file_statuses
            .iter_mut()
            .flat_map(|(_, status)| status.verify_statuses.timeout_all())
        {
            match status {
                VerifyStatus::Ongoing => {
                    diagnostics.push(
                        Diagnostic::new(ReportKind::Error, name.span())
                            .with_message("Timed out while verifying this procedure"),
                    );
                }
                VerifyStatus::Todo => {
                    diagnostics.push(
                        Diagnostic::new(ReportKind::Warning, name.span())
                            .with_message("Skipped this procedure due to timeout"),
                    );
                }
                _ => unreachable!(),
            }
        }

        for mut diagnostic in diagnostics {
            if let Some(note) = super::TIMEOUT_NOTE {
                diagnostic = diagnostic.with_note(note);
            }
            self.add_diagnostic(diagnostic)?;
        }

        self.publish_document_statuses()?;
        Ok(())
    }

    fn clear_reported_file_state(&mut self, file_id: FileId) -> Result<(), ServerError> {
        let Some(status) = self.file_statuses.get_mut(&file_id) else {
            return Ok(());
        };
        let had_explanations = !status.vc_explanations.is_empty();
        status.clear();
        self.publish_diagnostics()?;
        self.publish_document_statuses()?;
        if had_explanations {
            self.publish_explanations()?;
        }
        // subsequent edits need no further notifications until verification produces new results
        self.file_statuses.remove(&file_id);
        Ok(())
    }

    fn file_id(&self, document: VersionedTextDocumentIdentifier) -> Option<FileId> {
        self.files
            .lock()
            .unwrap()
            .find(&SourceFilePath::Lsp(document))
            .map(|file| file.id)
    }

    fn finish_verification(
        &mut self,
        verification: Verification,
        result: Result<bool, CaesarError>,
    ) -> Result<(), ServerError> {
        let Verification { id, file_id, .. } = verification;
        let response = match result {
            Ok(_) => Response::new_ok(id, Value::Null),
            Err(CaesarError::Diagnostic(diagnostic)) => {
                self.add_diagnostic(diagnostic)?;
                self.set_file_status_type(&file_id, FileStatusType::Invalid)?;
                Response::new_ok(id, Value::Null)
            }
            Err(CaesarError::LimitError(LimitError::Interrupted)) => Response::new_err(
                id,
                ErrorCode::RequestCanceled as i32,
                "verification canceled".to_owned(),
            ),
            Err(CaesarError::LimitError(LimitError::Timeout | LimitError::Oom)) => {
                self.handle_timeout_for_results()?;
                self.set_file_status_type(&file_id, FileStatusType::Timeout)?;
                Response::new_ok(id, Value::Null)
            }
            Err(err) => Response::new_err(id, ErrorCode::RequestFailed as i32, err.to_string()),
        };
        self.send(response)
    }
}

impl Server for LspServer {
    fn get_file(&self, file_id: FileId) -> Option<Arc<StoredFile>> {
        self.files.lock().unwrap().get(file_id).cloned()
    }

    fn get_files_internal(&mut self) -> &Mutex<Files> {
        &self.files
    }

    fn add_diagnostic(&mut self, diagnostic: Diagnostic) -> Result<(), CaesarError> {
        self.file_statuses
            .entry(diagnostic.span().file())
            .or_default()
            .diagnostics
            .push(diagnostic);

        self.publish_diagnostics()
            .map_err(CaesarError::ServerError)?;
        Ok(())
    }

    fn add_or_throw_diagnostic(&mut self, diagnostic: Diagnostic) -> Result<(), CaesarError> {
        let werr =
            matches!(&self.state, SessionState::Running(options) if options.input_options.werr);
        let diagnostic = unless_fatal_error(werr, diagnostic)?;
        self.add_diagnostic(diagnostic)
    }

    fn add_vc_explanation(&mut self, explanation: VcExplanation) -> Result<(), CaesarError> {
        let files = self.files.lock().unwrap();
        for explanation in explanation {
            let Some((_, range)) = explanation.span.to_lsp(&files) else {
                continue;
            };
            self.file_statuses
                .entry(explanation.span.file())
                .or_default()
                .vc_explanations
                .push((range, explanation.render(&files)));
        }
        drop(files);
        self.publish_explanations()
            .map_err(CaesarError::ServerError)?;
        Ok(())
    }

    fn register_source_unit(
        &mut self,
        source_unit: &mut Item<SourceUnit>,
    ) -> Result<(), CaesarError> {
        let name = source_unit.name().clone();
        let statuses = &mut self
            .file_statuses
            .entry(name.span().file())
            .or_default()
            .verify_statuses;

        // only register source units that are procedures
        if let SourceUnit::Decl(DeclKind::ProcDecl(decl)) = source_unit.enter_mut().deref() {
            // ... and they must have a body, otherwise they trivially verify
            if decl.borrow().body.borrow().is_some() {
                statuses.update_status(&name, VerifyStatus::Todo);
                self.publish_document_statuses()
                    .map_err(CaesarError::ServerError)?;
            }
        }
        Ok(())
    }

    fn set_ongoing_unit(&mut self, name: &SourceUnitName) -> Result<(), CaesarError> {
        let statuses = &mut self
            .file_statuses
            .entry(name.span().file())
            .or_default()
            .verify_statuses;

        statuses.update_status(name, VerifyStatus::Ongoing);
        self.set_file_status_type(&name.span().file(), FileStatusType::Ongoing)?;

        self.publish_document_statuses()
            .map_err(CaesarError::ServerError)?;
        Ok(())
    }

    fn set_file_status_type(
        &mut self,
        file_id: &FileId,
        status_type: FileStatusType,
    ) -> Result<(), CaesarError> {
        let doc_status = self.file_statuses.entry(*file_id).or_default();
        doc_status.status_type = status_type;
        self.publish_document_statuses()
            .map_err(CaesarError::ServerError)?;
        Ok(())
    }

    fn handle_vc_check_result<'smt, 'ctx>(
        &mut self,
        name: &SourceUnitName,
        result: &mut SmtVcProveResult<'ctx>,
        translate: &mut TranslateExprs<'smt, 'ctx>,
        proc_soundness: &ProcSoundness,
    ) -> Result<(), ServerError> {
        result.emit_diagnostics(name.span(), self, translate, proc_soundness)?;
        let statuses = &mut self
            .file_statuses
            .entry(name.span().file())
            .or_default()
            .verify_statuses;

        statuses.update_status(
            name,
            VerifyStatus::from_prove_result(&result.prove_result, proc_soundness),
        );

        // If every procedure in the file has been verified, we can set the file status type to Done.
        if statuses
            .results
            .iter()
            .all(|(_, status)| !matches!(status, VerifyStatus::Todo | VerifyStatus::Ongoing))
            && let Some(status) = self.file_statuses.get_mut(&name.span().file())
        {
            status.status_type = FileStatusType::Done;
        }

        self.publish_document_statuses()?;
        Ok(())
    }
}
