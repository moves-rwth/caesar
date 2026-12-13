import { TextDocumentIdentifier } from "vscode-languageclient";
import { ExtensionContext, commands } from "vscode";
import { CaesarClient, ServerBackend } from "./CaesarClient";
import { StatusBarComponent } from "./StatusBarComponent";
import { GutterStatusComponent } from "./GutterStatusComponent";
import { ComputedPreComponent } from "./ComputedPreComponent";
import { registerReferenceHovers } from "./ReferenceHoverProvider";
import { ServerConfig } from "./Config";
import { ConfigurationConstants } from "./constants";
import { WalkthroughComponent } from "./WalkthroughComponent";
import Logger from "./Logger";
import { getExtensionVersion } from "./version";

export class DocumentMap<T> {
    private map = new Map<string, [TextDocumentIdentifier, T]>();

    public insert(document_id: TextDocumentIdentifier, value: T) {
        this.map.set(document_id.uri.toString(), [document_id, value]);
    }

    public get(document_id: TextDocumentIdentifier): T | undefined {
        const res = this.map.get(document_id.uri.toString());
        if (res !== undefined) {
            return res[1];
        }
        return undefined;
    }

    public entries(): [TextDocumentIdentifier, T][] {
        return Array.from(this.map.values());
    }

    public remove(document_id: TextDocumentIdentifier) {
        this.map.delete(document_id.uri.toString());
    }
}

type CreateBackend = (verifier: Verifier) => ServerBackend;

/** The standalone editor supplies extension assets and owns the lifetime of the subscriptions. */
export type VerifierContext = Pick<ExtensionContext, "extension" | "extensionUri" | "subscriptions">;

export class Verifier {
    public readonly logger = new Logger();
    public readonly client: CaesarClient;

    constructor(
        public readonly context: VerifierContext,
        createBackend: CreateBackend,
        public readonly walkthrough?: WalkthroughComponent,
    ) {
        context.subscriptions.push(
            this.logger.outputChannel,
            registerReferenceHovers(context.extensionUri),
            commands.registerCommand('caesar.showOutput', () => this.logger.show()),
        );

        this.logger.info(`Starting Caesar for VSCode ${getExtensionVersion(context).toString()}.`);
        this.client = new CaesarClient(this, createBackend(this));
        new GutterStatusComponent(this);
        new ComputedPreComponent(this);
    }
}

export async function activateVerifier(context: ExtensionContext, createBackend: CreateBackend) {
    const verifier = new Verifier(context, createBackend, new WalkthroughComponent(context));
    new StatusBarComponent(verifier);
    if (ServerConfig.get(ConfigurationConstants.autoStartServer)) {
        await verifier.client.start(false);
    }
}
