import * as vscode from 'vscode';
import { BrowserMessageReader, BrowserMessageWriter } from 'vscode-languageclient/browser';
import { activateVerifier } from './Verifier';
import { WasmServer } from './WasmServer';

export function activate(context: vscode.ExtensionContext) {
    return activateVerifier(context, () => createBrowserServer(context.extensionUri));
}

/** The playground serves the worker at a build-generated URL outside the extension filesystem. */
export function createBrowserServer(extensionUri: vscode.Uri, workerUrl?: string) {
    return new WasmServer(extensionUri, (script, wasm) => startWorker(workerUrl ?? script.toString(true), wasm));
}

function startWorker(url: string, wasm: Uint8Array) {
    const worker = new Worker(url);
    worker.postMessage(wasm);
    return {
        reader: new BrowserMessageReader(worker),
        writer: new BrowserMessageWriter(worker),
        terminate: () => worker.terminate(),
    };
}
