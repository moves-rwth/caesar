import * as vscode from 'vscode';
import * as path from 'path';
import * as fs from 'fs/promises';
import * as semver from 'semver';
import { Executable, LanguageClient, LanguageClientOptions } from 'vscode-languageclient/node';
import type { ServerBackend } from './CaesarClient';
import { ConfigurationConstants } from './constants';
import { serverArgs, ServerConfig } from './Config';
import { ServerInstaller } from './ServerInstaller';
import type { Verifier } from './Verifier';
import { getExtensionVersion, isPatchCompatible } from './version';

/** Native process launch, installation and version compatibility. */
export class DesktopServer implements ServerBackend {
    private readonly installer: ServerInstaller;

    constructor(private readonly verifier: Verifier) {
        this.installer = new ServerInstaller(verifier.context, verifier);
        void this.installer.regularlyCheckForUpdatesIfEnabled();
    }

    async createClient(options: LanguageClientOptions, recommendInstallation: boolean): Promise<LanguageClient | null> {
        const executable = await this.getExecutable('lsp', recommendInstallation);
        if (!executable) {
            return null;
        }
        const clientSemver = getExtensionVersion(this.verifier.context);
        const client = new LanguageClient('caesar', 'Caesar', executable, options);

        // check server version
        client.onNotification("custom/caesarReady", ({ version: serverVersion }: { version: string }) => {
            const serverSemver = semver.parse(serverVersion);
            if (!serverSemver) {
                return;
            }
            if (!isPatchCompatible(serverSemver, clientSemver)) {
                void vscode.window.showWarningMessage(`Caesar for VSCode (${clientSemver.toString()}) and Caesar server (${serverVersion}) have incompatible versions. You might see bugs. Consider updating both the extension and the server.`, "Update server").then(async (button) => {
                    if (button === "Update server") {
                        await this.installer.checkForUpdateOrInstall('command');
                    }
                });
            }
        });

        return client;
    }

    private async getExecutable(command: 'lsp' | 'verify', recommendInstallation: boolean): Promise<Executable | null> {
        let serverDirectory: string | undefined;
        let serverExecutable: string;
        const args: string[] = [];
        const installationChoice: string | undefined = ServerConfig.get(ConfigurationConstants.installationOptions);
        switch (installationChoice) {
            case ConfigurationConstants.installerBinaryOption: {
                let installed = await this.installer.getServerExecutable();
                if (!installed && recommendInstallation) {
                    await this.installer.checkForUpdateOrInstall('startup');
                    installed = await this.installer.getServerExecutable();
                    if (!installed) {
                        this.suggestInstallation();
                    }
                }
                if (!installed) {
                    return null;
                }
                serverExecutable = installed;
                break;
            }
            case ConfigurationConstants.userBinaryOption:
                serverExecutable = ServerConfig.get(ConfigurationConstants.binaryPath);
                if (serverExecutable === "") {
                    this.verifier.logger.error("Client: binary path is not set.");
                    void vscode.window.showErrorMessage("Caesar: Binary path is not set. Please set the path in the settings.", "Open settings").then(async () => {
                        await vscode.commands.executeCommand('workbench.action.openSettings', 'caesar.server');
                    });
                    throw new Error("Installation path is not set");
                }
                break;
            case ConfigurationConstants.sourceCodeOption:
                serverDirectory = ServerConfig.get(ConfigurationConstants.sourcePath);
                if (serverDirectory === "" || serverDirectory === undefined) {
                    this.verifier.logger.error("Client: source path is not set.");
                    void vscode.window.showErrorMessage("Caesar: Source path is not set. Please set the path in the settings.", "Open settings").then(async () => {
                        await vscode.commands.executeCommand('workbench.action.openSettings', 'caesar.server');
                    });
                    throw new Error("Installation path is not set");
                }
                try {
                    const cargoTomlPath = path.join(serverDirectory, "Cargo.toml");
                    await fs.access(cargoTomlPath, fs.constants.R_OK);
                } catch (error) {
                    this.verifier.logger.error("Client: source path does not have a Cargo.toml.");
                    void vscode.window.showErrorMessage("Caesar: Cargo.toml file is not found in the path. Please check the path in the settings.");
                    throw new Error("Cargo.toml file is not found in the path", { cause: error });
                }
                serverExecutable = "cargo";
                args.push('run', '--');
                break;
            default:
                this.verifier.logger.error("Client: unknown installation choice config setting", installationChoice);
                throw new Error(`Unknown config setting`);
        }

        args.push(command);
        if (command === 'lsp') {
            args.push('--debug');
        }
        args.push(...serverArgs());

        return {
            command: serverExecutable,
            args,
            options: {
                cwd: serverDirectory,
                env: {
                    ...process.env,
                    "NO_COLOR": "1",
                    "RUST_LOG": "caesar=info",
                    "RUST_BACKTRACE": "1"
                },
            }
        };
    }

    private suggestInstallation() {
        void vscode.window.showErrorMessage(
            "The Caesar server binary is required. Retry the download or select another installation method.",
            "Retry installation", "Open settings",
        ).then(async choice => {
            if (choice === "Open settings") {
                await vscode.commands.executeCommand('workbench.action.openSettings', 'caesar.server');
            } else if (choice === "Retry installation") {
                await this.installer.checkForUpdateOrInstall('command');
            }
        });
    }

    async copyCommand() {
        const executable = await this.getExecutable('verify', true);
        if (executable === null) {
            void vscode.window.showErrorMessage("No Caesar server available.");
            return;
        }
        const command = '"' + executable.command.replace(/(["'$`\\])/g, '\\$1') + '"';
        let line = [command, ...executable.args ?? []].join(" ");
        let cwd = executable.options && executable.options.cwd;
        if (cwd !== undefined) {
            cwd = '"' + cwd.replace(/(["'$`\\])/g, '\\$1') + '"';
            line = `cd ${cwd}; ${line}`;
        }
        await vscode.env.clipboard.writeText(line);
    }
}
