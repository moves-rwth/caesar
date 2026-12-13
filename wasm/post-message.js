// Emscripten import used by the Rust language server in the worker.
addToLibrary({
    caesar_post_message__deps: ['$UTF8ToString'],
    caesar_post_message(ptr, len) {
        Module['port'].postMessage({ jsonrpc: '2.0', ...JSON.parse(UTF8ToString(ptr, len)) });
    }
});
