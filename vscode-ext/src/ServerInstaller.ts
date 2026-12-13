import * as fs from 'fs/promises';
import * as path from 'path';
import * as tar from 'tar';
import { ExtensionContext, Progress, ProgressLocation, Uri, commands, env, window } from 'vscode';
import AdmZip from "adm-zip";
import { InstallerConfig } from './Config';
import { Verifier } from './Verifier';
import * as semver from 'semver';
import { getExtensionVersion, isPatchCompatible } from './version';
import * as os from 'os';
import Logger from './Logger';

export class ServerInstaller {
    readonly CAESAR_GITHUB_USER = "moves-rwth";
    readonly CAESAR_GITHUB_REPO = "caesar";
    readonly GLOBAL_STORAGE_DIR = "caesar-download";
    readonly CHECK_INTERVAL_MILLIS = 24 * 60 * 60 * 1000; // 24 hours

    private context: ExtensionContext;
    private verifier: Verifier;
    private installRoot: string;

    public constructor(context: ExtensionContext, verifier: Verifier) {
        this.context = context;
        this.verifier = verifier;
        this.installRoot = path.join(context.globalStorageUri.fsPath, this.GLOBAL_STORAGE_DIR);

        this.context.subscriptions.push(commands.registerCommand('caesar.checkUpdate', async () => {
            try {
                await this.checkForUpdateOrInstall('command');
            } catch (err) {
                this.verifier.logger.error("Installer: failed to check for updates.", err);
                if (!(err instanceof Error)) { throw err; }
                // this command is invoked from a walkthrough. when called from
                // walkthroughs or markdown links, command errors are not shown
                // to the user. so we need to do it manually.
                void window.showErrorMessage(`Failed to check for Caesar updates: ${err.message}`);
            }
        }));

        this.context.subscriptions.push(commands.registerCommand('caesar.uninstall', async () => {
            await this.uninstall(true);
        }));
    }

    public async regularlyCheckForUpdatesIfEnabled(): Promise<boolean> {
        const enabled: boolean = InstallerConfig.get("autoCheck");
        if (enabled) {
            const lastCheck = this.context.globalState.get<number>('lastDependencyCheck');
            const now = Date.now();
            // Check if it's time to perform another check
            if (lastCheck && now - lastCheck < this.CHECK_INTERVAL_MILLIS) {
                return false;
            }
            try {
                await this.checkForUpdateOrInstall('automatic');
            } catch (error) {
                this.verifier.logger.error("Installer: Error while regularly checking for updates", error);
                return true;
            }
            await this.context.globalState.update('lastDependencyCheck', now);
            return true;
        }
        return false;
    }

    public async getServerExecutable(): Promise<string | null> {
        const binaryName = getPlatformAssetExecutableName();
        if (binaryName === null) {
            return null;
        }
        const binaryPath = path.join(this.installRoot, binaryName);
        try {
            await fs.access(binaryPath, fs.constants.X_OK);
            return binaryPath;
        } catch (err) {
            this.verifier.logger.info(`Installer: failed to access server executable at ${binaryPath}.`, err);
            if (!(err instanceof Error)) { throw err; }
            return null;
        }
    }

    public async checkForUpdateOrInstall(reason: 'command' | 'automatic' | 'startup') {
        const notifyNoNewVersion = reason !== 'automatic';
        this.verifier.logger.info(`Installer: checking for updates (silent: ${!notifyNoNewVersion}).`);

        const assetFilter = getPlatformAssetFilter(this.verifier.logger);
        if (assetFilter === null) {
            void window.showErrorMessage("We do not provide Caesar binaries for your platform. Please provide your own binary or compile from source. Change the `caesar.server.installationOptions` setting accordingly.", "Open settings").then(async (command) => {
                if (command === "Open settings") {
                    await commands.executeCommand('workbench.action.openSettings', 'caesar.server');
                }
            });
            return;
        }

        const prerelease: boolean = InstallerConfig.get("nightly");
        const release = await this.getLatestReleaseAsset(prerelease, assetFilter);

        if (release === null) {
            this.verifier.logger.info("Installer: No binary available for platform");
            if (notifyNoNewVersion) {
                void window.showInformationMessage(`There is no Caesar binary for your platform available. Refer to our installation instructions for other options`, "Go to installation instructions").then(async (button) => {
                    if (button === "Go to installation instructions") {
                        await env.openExternal(Uri.parse("https://www.caesarverifier.org/docs/getting-started/installation"));
                    }
                });
            }
            return;
        }

        const currentVersion: string | undefined = this.context.globalState.get("installedVersion");
        const isInstalled = (await this.getServerExecutable()) !== null;
        if (isInstalled && currentVersion === hashRelease(release)) {
            this.verifier.logger.info(`Installer: Current version ${currentVersion} is up to date with ${release.releaseName}.`);
            if (notifyNoNewVersion) {
                void window.showInformationMessage(`No new version of Caesar available. You're up to date with ${release.releaseName} (${release.date}).`);
            }
            return;
        }
        this.verifier.logger.info(`Installer: Current version ${currentVersion} can be updated to new version ${release.releaseName}.`);
        const message = isInstalled ? `New version of Caesar available: ${release.releaseName} (${release.date})` : `Do you want to install Caesar (${release.releaseName}, ${release.date})?`;
        const button = isInstalled ? "Update" : "Install";
        const selected = await window.showInformationMessage(message, button);
        if (selected === button) {
            // During startup the caller will launch the newly installed executable.
            await this.installAsset(release, reason !== 'startup');
        }
    }

    public async uninstall(notifyUninstalled: boolean) {
        this.verifier.logger.info("Installer: uninstalling Caesar binary");
        await this.verifier.client.stop();
        await fs.rm(this.installRoot, { recursive: true, force: true, maxRetries: 5 });
        await this.context.globalState.update('lastDependencyCheck', undefined);
        await this.context.globalState.update("installedVersion", undefined);
        await this.verifier.walkthrough?.setBinaryInstalled(false);
        if (notifyUninstalled) {
            void window.showInformationMessage("Removed Caesar binary.");
        }
    }

    private async installAsset(release: ReleaseAsset, restart: boolean) {
        await window.withProgress({
            location: ProgressLocation.Notification,
            title: "Installing Caesar",
            cancellable: false
        }, async (progress) => {
            try {
                await this.installAssetWithProgress(release, restart, progress);
            } catch (err) {
                this.verifier.logger.error("Installer: error during asset installation.", err);
                // make the progress disappear on error
                progress.report({ increment: 100 });
                throw err;
            }
        });
    }

    private async installAssetWithProgress(release: ReleaseAsset, restart: boolean, progress: Progress<{ increment: number, message?: string }>) {
        this.verifier.logger.info(`Installer: downloading ${release.releaseName} (${release.url})`);
        progress.report({ increment: 25, message: "Downloading..." });

        // Stage outside the installation directory so other windows cannot remove the download.
        const storageRoot = this.context.globalStorageUri.fsPath;
        await fs.mkdir(storageRoot, { recursive: true });
        const stagingRoot = await fs.mkdtemp(path.join(storageRoot, "caesar-install-"));
        try {
            const { default: got } = await import('got');
            const data = await got.get(release.url, {
                headers: {
                    // must be set to download the binary, otherwise we get release JSON info
                    Accept: 'application/octet-stream',
                },
            }).buffer();

            const assetPath = path.join(stagingRoot, `asset.${release.extension}`);
            await fs.writeFile(assetPath, data);

            this.verifier.logger.info(`Installer: downloaded release. extracting ${assetPath}`);
            progress.report({ increment: 40, message: "Unpacking..." });

            if (release.extension === "zip") {
                const zip = new AdmZip(assetPath);
                await zip.extractAllToAsync(stagingRoot, true, true);
            } else if (release.extension === "tar.gz") {
                await tar.extract({
                    file: assetPath,
                    cwd: stagingRoot,
                    strip: 1,
                });
            } else {
                throw new Error(`Unsupported archive type: ${release.extension}`);
            }

            const binaryName = getPlatformAssetExecutableName();
            if (binaryName === null) {
                throw new Error("No Caesar binary available for this platform");
            }
            const stagedBinary = path.join(stagingRoot, binaryName);
            await fs.access(stagedBinary, fs.constants.X_OK);

            // Keep the old binary until its replacement is ready, then publish it in one rename.
            if (restart) {
                await this.verifier.client.stop();
            }
            await fs.mkdir(this.installRoot, { recursive: true });
            await fs.rename(stagedBinary, path.join(this.installRoot, binaryName));
            await this.context.globalState.update("installedVersion", hashRelease(release));
        } finally {
            try {
                await fs.rm(stagingRoot, { recursive: true, force: true, maxRetries: 5 });
            } catch (err) {
                this.verifier.logger.error(`Installer: failed to remove temporary directory ${stagingRoot}.`, err);
            }
        }

        if (!restart) {
            progress.report({ increment: 100, message: `Successfully installed ${release.releaseName}` });
            return;
        }

        this.verifier.logger.info(`Installer: extraction done, starting server.`);
        progress.report({ increment: 25, message: "Starting server..." });

        const success = await this.verifier.client.start(false);

        if (success) {
            this.verifier.logger.info(`Installer: server started.`);
            progress.report({ increment: 100, message: `Successfully installed ${release.releaseName}` });
            // the progress message disappears after completion
            void window.showInformationMessage(`Successfully installed Caesar ${release.releaseName}`);
        } else {
            this.verifier.logger.error("Installer: failed to start server after installation.");
            progress.report({ increment: 100 });
            void this.verifier.logger.showErrorMessage("Caesar failed to install");
        }
    }

    async getLatestReleaseAsset(prerelease: boolean, assetNameIncludes: string): Promise<ReleaseAsset | null> {
        const currentSemver = getExtensionVersion(this.context);

        const { Octokit } = await import('@octokit/rest');
        const octokit = new Octokit();

        try {
            const response = await octokit.repos.listReleases({
                owner: this.CAESAR_GITHUB_USER,
                repo: this.CAESAR_GITHUB_REPO,
            });

            const releases = response.data;

            for (const release of releases) {
                if (release.draft) {
                    continue;
                } else if (release.prerelease) {
                    if (!prerelease) {
                        this.verifier.logger.info(`Installer: skipping pre-release ${release.name} (${release.published_at})`);
                        continue;
                    }
                } else {
                    const releaseSemver = semver.parse(release.tag_name);
                    if (!releaseSemver || !isPatchCompatible(currentSemver, releaseSemver)) {
                        this.verifier.logger.info(`Installer: ${releaseSemver?.toString()} incompatible with current extension version ${currentSemver.toString()}`);
                        continue;
                    }
                }

                for (const asset of release.assets) {
                    if (asset.name.includes(assetNameIncludes)) {
                        let extension;
                        if (asset.name.endsWith(".zip")) {
                            extension = "zip";
                        } else if (asset.name.endsWith("tar.gz")) {
                            extension = "tar.gz";
                        } else {
                            throw new Error(`Unsupported file type for asset: ${asset.name}`);
                        }
                        return {
                            releaseName: release.name || "(no name)",
                            date: asset.updated_at,
                            url: asset.url,
                            extension
                        };
                    }
                }
            }
        } catch (error: any) {
            this.verifier.logger.error(`Installer: failed to fetch releases or process assets.`, error);
            throw new Error(`Failed to fetch releases or process assets: ${error}`, { cause: error });
        }
        return null;
    }
}

interface ReleaseAsset {
    releaseName: string,
    date: string,
    url: string,
    extension: string,
};

function hashRelease(asset: ReleaseAsset): string {
    return `${asset.releaseName}-${asset.date}`;
}

function getPlatformAssetFilter(logger: Logger): string | null {
    const platform = os.platform();
    const arch = os.arch();
    switch (platform) {
        case "linux":
            if (arch === "x64") {
                return "x86_64-unknown-linux";
            } else {
                return null;
            }
        case "win32":
            if (arch === "x64") {
                return "x86_64-pc-windows";
            } else {
                return null;
            }
        case "darwin":
            if (arch === "x64") {
                return "x86_64-apple-darwin";
            } else if (arch === "arm64") {
                return "aarch64-apple-darwin";
            } else {
                return null;
            }
        default:
            logger.error(`Unsupported platform: ${platform}`);
            return null;
    }
}

function getPlatformAssetExecutableName(): string | null {
    const platform = os.platform();
    switch (platform) {
        case "linux":
        case "darwin":
            return "caesar";
        case "win32":
            return "caesar.exe";
        default:
            console.log(`Unsupported platform: ${platform}`);
            return null;
    }
}
