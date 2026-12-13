import * as vscode from 'vscode';
import {Verifier} from '../../vscode-ext/src/Verifier';
import {createBrowserServer} from '../../vscode-ext/src/webExtension';
import workerUrl from '../../wasm/dist/caesar.js?url';

// Load the extension only after Monaco has registered the default VS Code API.
export function createVerifier(id: string) {
  const extension = vscode.extensions.getExtension(id);
  if (!extension) throw new Error('The HeyVL extension did not load.');
  const {extensionUri} = extension;
  const subscriptions: vscode.Disposable[] = [];
  const verifier = new Verifier({extension, extensionUri, subscriptions},
    () => createBrowserServer(extensionUri, workerUrl));
  window.addEventListener('pagehide', event => {
    if (!event.persisted) vscode.Disposable.from(...subscriptions).dispose();
  });
  return verifier.client;
}
