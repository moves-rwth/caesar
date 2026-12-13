import { ExtensionContext } from 'vscode';
import { DesktopServer } from './DesktopServer';
import { activateVerifier } from './Verifier';

export function activate(context: ExtensionContext) {
    return activateVerifier(context, verifier => new DesktopServer(context, verifier));
}
