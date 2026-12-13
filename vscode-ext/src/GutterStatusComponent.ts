import * as vscode from 'vscode';
import { GutterInformationViewConfig } from "./Config";
import { ServerStatus, VerifyResult } from "./CaesarClient";
import type { Verifier } from "./Verifier";
import { ConfigurationConstants } from "./constants";

const PULSE_MS = 130;
const LAUREL_FRAME_MS = 300;

interface Marker {
    result: VerifyResult;
    arrived: number;
}

interface Gutter {
    version: number;
    lines: Map<number, Marker>;
}

type Icon = vscode.TextEditorDecorationType;

export class GutterStatusComponent {
    private readonly icons: Map<VerifyResult, { normal: Icon; small: Icon }>;
    private readonly laurels: Icon[];
    private readonly gutters = new Map<string, Gutter>();
    private checking?: { document: vscode.TextDocument; started: number; previous?: Gutter };
    private timer?: ReturnType<typeof setTimeout>;

    constructor(verifier: Verifier) {
        const { context, client } = verifier;
        const icon = (name: string, gutterIconSize = "100%") => {
            const decoration = vscode.window.createTextEditorDecorationType({
                gutterIconSize,
                gutterIconPath: vscode.Uri.joinPath(context.extensionUri, "images/gutter-icons", name),
            });
            context.subscriptions.push(decoration);
            return decoration;
        };
        const result = (name: string) => ({ normal: icon(name), small: icon(name, "70%") });
        this.icons = new Map([
            [VerifyResult.Verified, result("verified.svg")],
            [VerifyResult.Refuted, result("refuted.svg")],
            [VerifyResult.Failed, result("error.svg")],
            [VerifyResult.Unknown, result("unknown.svg")],
        ]);
        this.laurels = [icon("laurel-0.svg"), icon("laurel-1.svg")];

        context.subscriptions.push(
            { dispose: () => clearTimeout(this.timer) },
            vscode.workspace.onDidChangeConfiguration(event => {
                if (GutterInformationViewConfig.isAffected(event)) { this.render(); }
            }),
            vscode.window.onDidChangeVisibleTextEditors(() => this.render()),
            vscode.workspace.onDidCloseTextDocument(document => {
                this.gutters.delete(document.uri.toString());
                if (this.checking?.document === document) { this.checking = undefined; }
                this.render();
            }),
        );

        client.onStatusUpdate((status, document) => {
            this.checking = status === ServerStatus.Verifying && document
                ? { document, started: performance.now(), previous: this.gutters.get(document.uri.toString()) }
                : undefined;
            if (status === ServerStatus.Stopped || status === ServerStatus.Error) {
                this.gutters.clear();
            }
            this.render();
        });

        client.onDocumentVerifyStatus(({ document, verify_statuses }) => {
            // Each notification contains the whole file, including already completed procedures.
            const previous = this.gutters.get(document.uri);
            const lines = new Map<number, Marker>();
            const arrived = performance.now();
            for (const [range, state] of verify_statuses) {
                const line = range.start.line;
                const result = state === VerifyResult.Timeout ? VerifyResult.Unknown : state;
                const old = previous?.version === document.version ? previous.lines.get(line) : undefined;
                lines.set(line, old?.result === result ? old : { result, arrived });
            }
            this.gutters.set(document.uri, { version: document.version, lines });
            this.render();
        });
    }

    private render() {
        clearTimeout(this.timer);
        const now = performance.now();
        const enabled: boolean = GutterInformationViewConfig.get(ConfigurationConstants.showGutterIcons);
        const animate: boolean = GutterInformationViewConfig.get(ConfigurationConstants.showGutterAnimation);
        let next = Infinity;

        for (const editor of vscode.window.visibleTextEditors) {
            const { document } = editor;
            if (document.languageId !== "heyvl") { continue; }
            const gutter = this.gutters.get(document.uri.toString());
            const check = this.checking?.document === document ? this.checking : undefined;
            const ranges = new Map<Icon, vscode.Range[]>();
            const add = (icon: Icon, line: number) => {
                if (!ranges.has(icon)) { ranges.set(icon, []); }
                ranges.get(icon)!.push(new vscode.Range(line, 0, line, 0));
            };

            if (enabled && gutter?.version === document.version) {
                const frame = check ? Math.floor((now - check.started) / LAUREL_FRAME_MS) : 0;
                // Keep a recheck in place until the new result arrives or the first laurel is due.
                if (check && frame === 0 && check.previous?.version === document.version) {
                    for (const [line, marker] of check.previous.lines) {
                        const current = gutter.lines.get(line);
                        if (current && current !== marker && this.icons.has(current.result)) { continue; }
                        const icon = this.icons.get(marker.result);
                        if (icon) { add(animate ? icon.small : icon.normal, line); }
                    }
                    next = Math.min(next, check.started + LAUREL_FRAME_MS);
                }
                for (const [line, marker] of gutter.lines) {
                    if (check && frame === 0 && check.previous?.lines.get(line) === marker) { continue; }
                    const icon = this.icons.get(marker.result);
                    if (icon) {
                        const end = marker.arrived + PULSE_MS;
                        const pulse = animate && now < end;
                        add(pulse ? icon.small : icon.normal, line);
                        if (pulse) { next = Math.min(next, end); }
                    } else if (animate && check) {
                        if (frame > 0) { add(this.laurels[(frame - 1) % this.laurels.length], line); }
                        next = Math.min(next, check.started + (frame + 1) * LAUREL_FRAME_MS);
                    }
                }
            }

            for (const { normal, small } of this.icons.values()) {
                editor.setDecorations(normal, ranges.get(normal) ?? []);
                editor.setDecorations(small, ranges.get(small) ?? []);
            }
            for (const icon of this.laurels) {
                editor.setDecorations(icon, ranges.get(icon) ?? []);
            }
        }

        if (Number.isFinite(next)) {
            this.timer = setTimeout(() => this.render(), Math.ceil(next - now));
        }
    }
}
