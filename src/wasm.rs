//! JSON transport for the embedded language server in an Emscripten worker.

use std::{
    cell::RefCell,
    ffi::{CStr, c_char},
};

use lsp_server::Message;

use crate::{LanguageServer, ServerError};

unsafe extern "C" {
    fn caesar_post_message(bytes: *const u8, len: usize);
}

fn send(message: Message) -> Result<(), ServerError> {
    let bytes = serde_json::to_vec(&message)?;
    // safety: the JavaScript import copies the JSON synchronously
    unsafe { caesar_post_message(bytes.as_ptr(), bytes.len()) };
    Ok(())
}

/// Dispatch one JSON-RPC message on this worker's language server.
///
/// # Safety
/// `input` must point to a NUL-terminated UTF-8 string for the duration of this call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn caesar_message(input: *const c_char) {
    thread_local! {
        static SERVER: RefCell<LanguageServer> = RefCell::new(LanguageServer::new(send));
    }
    // safety: Emscripten's ccall supplies a temporary NUL-terminated string
    let bytes = unsafe { CStr::from_ptr(input) }.to_bytes();
    let message = serde_json::from_slice(bytes).expect("invalid LSP message");
    SERVER.with_borrow_mut(|server| {
        server
            .handle_message(message)
            .expect("LSP transport failed")
    });
}
