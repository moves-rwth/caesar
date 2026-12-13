import * as vscode from 'vscode';
import { BaseLanguageClient, CloseAction, ErrorAction, LanguageClientOptions, MessageTransports } from 'vscode-languageclient';
import type { ServerBackend } from './CaesarClient';
import { serverArgs } from './Config';

interface WorkerTransport extends MessageTransports {
    terminate(): void;
}

type StartWorker = (script: vscode.Uri, wasm: Uint8Array) => WorkerTransport;

export class WasmServer implements ServerBackend {
    private readonly dist: vscode.Uri;
    private wasm?: Uint8Array;

    constructor(extensionUri: vscode.Uri, private readonly startWorker: StartWorker) {
        this.dist = vscode.Uri.joinPath(extensionUri, 'dist');
    }

    async createClient(options: LanguageClientOptions) {
        // Keep the bytes across restarts so toggling explanations does not download Z3 again.
        this.wasm ??= await vscode.workspace.fs.readFile(vscode.Uri.joinPath(this.dist, 'caesar.wasm'));
        const worker = this.startWorker(vscode.Uri.joinPath(this.dist, 'worker.js'), this.wasm);
        return new WorkerLanguageClient(options, worker);
    }

    async copyCommand() {
        await vscode.env.clipboard.writeText(['caesar', 'verify', ...serverArgs()].join(' '));
    }
}

/** A synchronous solver cannot receive an LSP shutdown while it is busy. */
class WorkerLanguageClient extends BaseLanguageClient {
    restartBeforeVerify = false;

    constructor(options: LanguageClientOptions, private readonly serverWorker: WorkerTransport) {
        super('caesar', 'Caesar', {
            ...options,
            initializationOptions: { ...options.initializationOptions, args: serverArgs() },
            errorHandler: {
                error: () => ({ action: ErrorAction.Continue }),
                closed: () => ({ action: CloseAction.DoNotRestart, handled: true }),
            },
            middleware: {
                sendRequest: async (method, params, token, next) => {
                    if (method !== 'custom/verify') {
                        return next(method, params, token);
                    }
                    const timeout: number = this.initializeResult?.caesarTimeoutMs;
                    this.restartBeforeVerify = true;
                    try {
                        return await this.withDeadline(timeout,
                            "Caesar timed out in WebAssembly. " +
                            "Try a longer timeout or install the native Caesar binary, which is usually faster.",
                            () => next(method, params, token));
                    } finally {
                        this.restartBeforeVerify = false;
                    }
                },
            },
        });
        serverWorker.reader.onError(error => {
            void this.abort("Caesar worker failed. " + error.message);
        });
    }

    protected createMessageTransports(): Promise<MessageTransports> {
        return Promise.resolve(this.serverWorker);
    }

    private async withDeadline<T>(ms: number, message: string, run: () => Promise<T>) {
        const timer = setTimeout(() => { void this.abort(message); }, ms);
        try {
            return await run();
        } finally {
            clearTimeout(timer);
        }
    }

    private async abort(message?: string) {
        this.serverWorker.terminate();
        if (message) {
            void vscode.window.showErrorMessage(message);
        }
        // Terminating a worker does not notify the language client of a closed transport.
        await this.handleConnectionClosed();
    }

    override start() {
        return this.withDeadline(60000, "The Caesar worker did not start in time.", () => super.start());
    }

    override async dispose() {
        try {
            if (this.restartBeforeVerify) {
                await this.abort();
            }
            await super.dispose();
        } finally {
            this.serverWorker.terminate();
        }
    }
}
