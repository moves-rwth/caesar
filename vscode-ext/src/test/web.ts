import * as vscode from 'vscode';

/** Check that edits to an unsaved document reach the verifier in VS Code for the Web. */
export async function run() {
    const extension = vscode.extensions.getExtension('rwth-moves.caesar');
    if (!extension || vscode.env.uiKind !== vscode.UIKind.Web) {
        throw new Error('Expected the Caesar extension in VS Code for the Web');
    }
    await extension.activate();
    const document = await vscode.workspace.openTextDocument({
        language: 'heyvl', content: 'proc example() -> () { assert false }',
    });
    const editor = await vscode.window.showTextDocument(document);

    async function verify(expected: string) {
        await vscode.commands.executeCommand('caesar.verify');
        // VS Code can apply the diagnostic update after the request completes.
        for (let i = 0; i < 100; i++) {
            const diagnostics = vscode.languages.getDiagnostics(document.uri);
            if (diagnostics.some(d => d.source === 'caesar' && d.message.includes(expected))) {
                return;
            }
            await new Promise(resolve => setTimeout(resolve, 50));
        }
        throw new Error(`Missing "${expected}" diagnostic for ${document.getText()}`);
    }

    await verify('Cannot cast');
    await editor.edit(edit => edit.replace(document.lineAt(0).range, 'proc example() -> () pre 2 post 1 { }'));
    await verify('Counter-example');
}
