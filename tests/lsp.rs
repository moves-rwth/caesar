use std::sync::mpsc;

use caesar::LanguageServer;
use lsp_server::{ErrorCode, Message};
use serde_json::json;

#[test]
fn stale_version_does_not_prevent_verifying_the_current_version() {
    let (tx, rx) = mpsc::channel();
    let mut server = LanguageServer::new(move |message| Ok(tx.send(message)?));
    let mut send = |message| {
        server
            .handle_message(serde_json::from_value(message).unwrap())
            .unwrap();
        rx.try_iter().find_map(|message| match message {
            Message::Response(response) => Some(response),
            _ => None,
        })
    };
    send(json!({"id": 1, "method": "initialize", "params": {"capabilities": {}}}));
    send(json!({"method": "initialized", "params": {}}));
    let uri = "untitled:example";
    send(json!({"method": "textDocument/didOpen", "params": {
        "textDocument": {"uri": uri, "languageId": "heyvl", "version": 2, "text": "proc example() -> () { }"}
    }}));
    let mut verify = |version| {
        send(json!({
            "id": version, "method": "custom/verify",
            "params": {"text_document": {"uri": uri, "version": version}}
        }))
        .unwrap()
        .response_result
    };
    assert_eq!(
        verify(1).unwrap_err().code,
        ErrorCode::ContentModified as i32
    );
    assert!(verify(2).is_ok());
}
