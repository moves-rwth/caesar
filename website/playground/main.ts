import * as vscode from 'vscode';
import * as monaco from 'monaco-editor';
import type {DocumentStatus} from '../../vscode-ext/src/CaesarClient';
import type {Span} from './api';
import {createEditor, updateSetting} from './editor';

// The surrounding Docusaurus component owns the controls and results.
// Each same-origin frame has its own VS Code services and a single document.
window.openHeyvl = async (options, host) => {
  const {editor, client, model, version, present} = await createEditor(document.getElementById('editor')!, options);
  const program = await vscode.workspace.openTextDocument(model.uri);
  let run = 0;
  let status: DocumentStatus | undefined;
  client.onDocumentVerifyStatus(update => { status = update; });

  function stop() {
    run++;
    return client.cancelVerification();
  }

  editor.onDidChangeModelContent(() => host.changed(model.getValue()));
  if (options.compact) {
    host.contentHeightChanged(editor.getContentHeight());
    editor.onDidContentSizeChange(event => {
      if (event.contentHeightChanged) host.contentHeightChanged(event.contentHeight);
    });
  }
  editor.addCommand(monaco.KeyMod.CtrlCmd | monaco.KeyCode.Enter, host.verify);
  editor.addCommand(monaco.KeyMod.CtrlCmd | monaco.KeyCode.KeyS, host.verify);

  const asRange = (range: Span) => new monaco.Range(range.start.line + 1, range.start.character + 1,
    range.end.line + 1, range.end.character + 1);
  return {
    version,
    stop,
    present,
    setTheme: dark => updateSetting('workbench.colorTheme', dark ? 'Dark Modern' : 'Light Modern'),
    replace(text) {
      editor.pushUndoStop();
      editor.executeEdits('example', [{range: model.getFullModelRange(), text}]);
      editor.pushUndoStop();
      editor.setPosition({lineNumber: 1, column: 1});
      editor.setScrollTop(0);
    },
    reveal(range) {
      editor.setSelection(asRange(range));
      editor.revealRangeInCenterIfOutsideViewport(asRange(range));
      editor.focus();
    },
    async verify(explain, focus) {
      const id = ++run;
      await updateSetting('caesar.server.explainVc', explain ? 'explain' : 'no');
      if (id !== run) return;
      // An embedded example can verify on page load without scrolling the article to the editor.
      if (focus) editor.focus();
      const elapsed = await client.verify(program, true);
      if (id !== run) return;
      const diagnostics = vscode.languages.getDiagnostics(model.uri).map(d => ({
        range: d.range, message: d.message, severity: d.severity,
        related: (d.relatedInformation ?? [])
          .filter(({location, message}) => message !== 'here' || !location.range.isEqual(d.range))
          .map(({location, message}) => ({range: location.range, message})),
      }));
      const current = elapsed !== undefined && status?.document.version === model.getVersionId() ? status : undefined;
      const procedures = (current?.verify_statuses ?? []).map(([range, result]) => ({
        range, result, name: model.getValueInRange(asRange(range)),
      }));
      return {
        state: current?.status_type, procedures, diagnostics,
        ms: elapsed === undefined ? undefined : Math.round(elapsed),
      };
    },
  };
};
