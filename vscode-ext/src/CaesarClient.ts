import {
    BaseLanguageClient,
    LanguageClientOptions,
    LSPErrorCodes,
    Range,
    ResponseError,
    VersionedTextDocumentIdentifier,
} from "vscode-languageclient";
import { TextDocument } from "vscode";
import * as vscode from "vscode";
import { ConfigurationConstants } from "./constants";
import { CaesarConfig, ServerConfig, ViewConfig } from "./Config";
import { getExtensionVersion } from "./version";
import { WalkthroughComponent } from "./WalkthroughComponent";
import type { Verifier, VerifierContext } from "./Verifier";
import Logger from "./Logger";

export enum ServerStatus {
    NotStarted,
    Stopped,
    Starting,
    Ready,
    Error,
    FailedToStart,
    Verifying,
}

export enum DocumentStatusType {
    Todo = "todo",
    Ongoing = "ongoing",
    Invalid = "invalid",
    Timeout = "timeout",
    Done = "done",
}

export enum VerifyResult {
    Todo = "todo",
    Ongoing = "ongoing",
    Verified = "verified",
    Refuted = "refuted",
    Failed = "failed",
    Unknown = "unknown",
    Timeout = "timeout",
}

export interface DocumentStatusNotification {
    document: VersionedTextDocumentIdentifier;
    status_type: DocumentStatusType;
    verify_statuses: [vscode.Range, VerifyResult][];
    status_counts: [VerifyResult, number][];
}

export type DocumentStatus = DocumentStatusNotification;

export interface ComputedPreNotification {
    document: VersionedTextDocumentIdentifier;
    pres: [range: Range, isBlock: boolean, steps: [string, string][]][];
}

/** A single-threaded server may need a fresh connection to interrupt a running verification. */
interface ServerConnection extends BaseLanguageClient {
    readonly restartBeforeVerify?: boolean;
}

export interface ServerBackend {
    createClient(options: LanguageClientOptions, recommendInstallation: boolean): Promise<ServerConnection | null>;
    copyCommand(): Promise<void>;
}

export class CaesarClient {
    private readonly logger: Logger;
    private readonly walkthrough?: WalkthroughComponent;
    private readonly context: VerifierContext;
    private client: ServerConnection | null = null;
    private lifecycle = Promise.resolve();
    private statusListeners = new Array<(status: ServerStatus, document?: TextDocument) => void>();
    private updateListeners = new Array<(update: DocumentStatusNotification) => void>();
    private computedPreListeners = new Array<(update: ComputedPreNotification) => void>();
    private needsRestart = false;
    private progress?: { finished: boolean };

    constructor(verifier: Verifier, private readonly backend: ServerBackend) {
        this.context = verifier.context;
        this.walkthrough = verifier.walkthrough;
        this.logger = verifier.logger;
        this.context.subscriptions.push({ dispose: () => this.stop() });

        this.context.subscriptions.push(
            vscode.commands.registerCommand('caesar.restartServer', () => this.restart()),
            vscode.commands.registerCommand('caesar.startServer', () => this.start(true)),
            vscode.commands.registerCommand('caesar.stopServer', () => this.stop()),
            vscode.commands.registerCommand('caesar.copyCommand', () => this.backend.copyCommand()),
            vscode.commands.registerCommand('caesar.verify', async () => {
                const editor = vscode.window.activeTextEditor;
                if (!editor) {
                    void vscode.window.showErrorMessage("There is no active text editor");
                    return;
                }
                return this.verify(editor.document, true);
            }),
        );

        const explainToggleCommandHandler = (setting: string) => {
            return async () => {
                const key = ConfigurationConstants.explainVc;
                const explainVc: string = ServerConfig.get(key);
                if (explainVc === setting) {
                    await ServerConfig.update(key, "no");
                    void vscode.window.showInformationMessage("Explanation of verification conditions disabled.");
                } else {
                    await ServerConfig.update(key, setting);
                    void vscode.window.showInformationMessage("VC explanations enabled. This will slow down verification! Run command again to disable.");
                }
                await this.restart();
                const openEditor = vscode.window.activeTextEditor;
                if (openEditor) {
                    await this.verify(openEditor.document);
                }
            };
        };

        this.context.subscriptions.push(
            vscode.commands.registerCommand('caesar.explainVc', explainToggleCommandHandler("explain")),
            vscode.commands.registerCommand('caesar.explainCoreVc', explainToggleCommandHandler("core")),
        );

        this.context.subscriptions.push(vscode.workspace.onDidChangeConfiguration((e: vscode.ConfigurationChangeEvent) => {
            if (ServerConfig.isAffected(e)) {
                this.needsRestart = true;
            }
        }));

        // listen to onDidSaveTextDocument events
        this.context.subscriptions.push(vscode.workspace.onDidSaveTextDocument((document) => {
            if (document.languageId !== "heyvl" || CaesarConfig.get(ConfigurationConstants.automaticVerification) !== "onsave") {
                return;
            }
            void this.verify(document);
        }));
    }

    private registerNotifications(client: BaseLanguageClient) {
        // Only render results for the document version the server verified.
        const isCurrent = (id: VersionedTextDocumentIdentifier) => this.client === client
            && vscode.workspace.textDocuments.some(doc => doc.uri.toString() === id.uri && doc.version === id.version);

        client.onNotification("custom/documentStatus", (params: DocumentStatusNotification) => {
            if (!isCurrent(params.document)) { return; }
            for (const listener of this.updateListeners) {
                listener(params);
            }
        });

        client.onNotification("custom/computedPre", (params: ComputedPreNotification) => {
            if (!isCurrent(params.document)) { return; }
            for (const listener of this.computedPreListeners) {
                listener(params);
            }
        });
    }

    // Serialize connection changes, leaving verification itself interruptible.
    private changeServer<T>(change: () => Promise<T>): Promise<T> {
        const result = this.lifecycle.then(change);
        this.lifecycle = result.then(() => undefined, () => undefined);
        return result;
    }

    start(recommendInstallation: boolean): Promise<boolean> {
        return this.changeServer(() => this.connect(recommendInstallation));
    }

    stop() {
        return this.changeServer(() => this.disconnect());
    }

    cancelVerification() {
        // An edit during the brief progress display need not restart a warm worker.
        if (this.progress?.finished) {
            this.progress = undefined;
            this.notifyStatusUpdate(ServerStatus.Ready);
            return Promise.resolve();
        }
        return this.stop();
    }

    private restart() {
        return this.changeServer(async () => {
            await this.disconnect();
            return this.connect(true);
        });
    }

    private async connect(recommendInstallation: boolean): Promise<boolean> {
        if (this.client?.isRunning() && !this.needsRestart) {
            return true;
        }
        await this.disconnect();
        this.needsRestart = false;
        this.logger.info("Client: starting Caesar server.");
        this.notifyStatusUpdate(ServerStatus.Starting);
        try {
            this.client = await this.backend.createClient({
                diagnosticCollectionName: 'caesar',
                initializationOptions: { vscodeExtensionVersion: getExtensionVersion(this.context).toString() },
                outputChannel: this.logger.outputChannel,
                documentSelector: [{ language: 'heyvl' }],
            }, recommendInstallation);
            if (!this.client) {
                this.notifyStatusUpdate(ServerStatus.FailedToStart);
                return false;
            }
            this.registerNotifications(this.client);
            await this.client.start();
        } catch (error) {
            await this.disconnect();
            this.logger.error("Client: failed to start Caesar server:", error);
            this.notifyStatusUpdate(ServerStatus.FailedToStart);
            void this.logger.showErrorMessage(`Failed to start Caesar server: ${String(error)}`);
            return false;
        }
        this.notifyStatusUpdate(ServerStatus.Ready);
        await this.walkthrough?.setBinaryInstalled(true);
        return true;
    }

    private async disconnect() {
        const client = this.client;
        if (!client) {
            return;
        }
        this.client = null;
        this.progress = undefined;
        this.logger.info("Client: stopping Caesar server.");
        try {
            await client.dispose();
        } catch (error) {
            this.logger.error("Client: failed to stop Caesar server:", error);
        }
        this.notifyStatusUpdate(ServerStatus.Stopped);
    }

    public async verify(document: TextDocument, manual = false) {
        const start = performance.now();
        if (document.languageId !== 'heyvl') {
            void vscode.window.showErrorMessage("Caesar can only verify HeyVL files");
            return;
        }
        const client = await this.changeServer(async () => {
            // Saving a document should respect an explicit stop.
            if (!manual && !this.client?.isRunning()) {
                return null;
            }
            if (this.client?.restartBeforeVerify) {
                await this.disconnect();
            }
            return await this.connect(manual) ? this.client : null;
        });
        if (!client || document.isClosed) {
            return;
        }
        const documentItem = client.code2ProtocolConverter.asVersionedTextDocumentIdentifier(document);
        const progress = { finished: false };
        this.progress = progress;

        this.logger.info("Client: verifying document.", document.uri);
        this.notifyStatusUpdate(ServerStatus.Verifying, document);
        try {
            await client.sendRequest('custom/verify', { text_document: documentItem });
            if (this.progress !== progress) { return; }
            progress.finished = true;
            // Measure the actual elapsed time before applying the minimum progress duration.
            const elapsed = performance.now() - start;
            const remaining = ViewConfig.get(ConfigurationConstants.minimumProgressTime) - elapsed;
            if (remaining > 0) {
                await new Promise(resolve => setTimeout(resolve, remaining));
                if (this.progress !== progress) { return; }
            }
            this.notifyStatusUpdate(ServerStatus.Ready);

            this.logger.info("Client: completed verification.", document.uri);
            await this.walkthrough?.setVerifiedHeyVL(true);
            return elapsed;
        } catch (error) {
            if (this.progress !== progress) { return; }
            if (error instanceof ResponseError && error.code === LSPErrorCodes.RequestCancelled) {
                this.notifyStatusUpdate(ServerStatus.Ready);
                return;
            }
            this.logger.error("Client: verification had an error:", document.uri, error);
            this.notifyStatusUpdate(ServerStatus.Error);
            if (client.isRunning()) {
                void this.logger.showErrorMessage(`Caesar verification failed. ${String(error)}`);
            }
            return undefined;
        } finally {
            if (this.progress === progress) { this.progress = undefined; }
        }
    }

    public onStatusUpdate(callback: (status: ServerStatus, document?: TextDocument) => void) {
        this.statusListeners.push(callback);
    }

    private notifyStatusUpdate(status: ServerStatus, document?: TextDocument) {
        for (const listener of this.statusListeners) {
            listener(status, document);
        }
    }

    public onDocumentVerifyStatus(callback: (update: DocumentStatusNotification) => void) {
        this.updateListeners.push(callback);
    }

    public onComputedPre(callback: (update: ComputedPreNotification) => void) {
        this.computedPreListeners.push(callback);
    }

}
