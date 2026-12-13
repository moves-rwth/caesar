import 'vscode/localExtensionHost';
import '../src/css/fonts.css';
import * as vscode from 'vscode';
import * as monaco from 'monaco-editor';
import EditorWorker from 'monaco-editor/esm/vs/editor/editor.worker?worker';
import {initialize} from '@codingame/monaco-vscode-api';
import {registerExtension, ExtensionHostKind} from '@codingame/monaco-vscode-api/extensions';
import configuration, {initUserConfiguration} from '@codingame/monaco-vscode-configuration-service-override';
import languages from '@codingame/monaco-vscode-languages-service-override';
import model from '@codingame/monaco-vscode-model-service-override';
import textmate from '@codingame/monaco-vscode-textmate-service-override';
import TextMateWorker from '@codingame/monaco-vscode-textmate-service-override/worker?worker';
import theme from '@codingame/monaco-vscode-theme-service-override';
import '@codingame/monaco-vscode-theme-defaults-default-extension';
import manifest from '../../vscode-ext/package.json';
import grammarUrl from '../../vscode-ext/heyvl/heyvl.tmLanguage.json?url';
import configUrl from '../../vscode-ext/heyvl/language-configuration.json?url';
import onigUrl from 'vscode-oniguruma/release/onig.wasm?url';
import wasmUrl from '../../wasm/dist/caesar.wasm?url';
import type {EditorOptions} from './api';

export async function updateSetting(key: string, value: unknown) {
  const config = vscode.workspace.getConfiguration();
  if (config.get(key) !== value) await config.update(key, value, vscode.ConfigurationTarget.Global);
}

function heyvlColors(keyword: string, builtin: string, constant: string, comment: string) {
  return {textMateRules: [
    {scope: ['keyword.control.heyvl', 'keyword.operator.heyvl', 'entity.name.tag'], settings: {foreground: keyword}},
    {scope: ['support.function.builtin', 'entity.name.type'], settings: {foreground: builtin}},
    {scope: ['constant.language.heyvl', 'constant.numeric.heyvl'], settings: {foreground: constant}},
    {scope: 'comment', settings: {foreground: comment}},
  ]};
}

export async function createEditor(element: HTMLElement, {source, args, dark, compact}: EditorOptions) {
  window.MonacoEnvironment = {
    getWorker: (_, label) => label === 'TextMateWorker' ? new TextMateWorker() : new EditorWorker(),
  };
  const {name, publisher, version, engines, contributes} = manifest;
  const extension = registerExtension({
    name, publisher, version, engines,
    contributes: {
      languages: contributes.languages, grammars: contributes.grammars,
      configuration: contributes.configuration, colors: contributes.colors,
    },
  }, ExtensionHostKind.LocalProcess);
  const register = (path: string, url: string) => extension.registerFileUrl(path, new URL(url, location.href).href);
  register('heyvl/heyvl.tmLanguage.json', grammarUrl);
  register('heyvl/language-configuration.json', configUrl);
  register('dist/onig.wasm', onigUrl);
  register('dist/caesar.wasm', wasmUrl);
  const icons = import.meta.glob<string>('../../vscode-ext/images/gutter-icons/*.svg', {eager: true, query: '?url', import: 'default'});
  for (const [file, url] of Object.entries(icons)) register(file.split('vscode-ext/')[1], url);

  const reducedMotion = window.matchMedia('(prefers-reduced-motion: reduce)');
  const motionSettings = () => ({
    'caesar.userInterface.minimumProgressTime': reducedMotion.matches ? 0 : undefined,
    'caesar.userInterface.gutterIcons.showGutterAnimations': reducedMotion.matches ? false : undefined,
  });
  await initUserConfiguration(JSON.stringify({
    ...motionSettings(),
    'workbench.colorTheme': dark ? 'Dark Modern' : 'Light Modern',
    'caesar.server.args': args.join(' '),
    'editor.tokenColorCustomizations': {
      '[Light Modern]': heyvlColors('#086f73', '#365fb8', '#a74343', '#596575'),
      '[Dark Modern]': heyvlColors('#c2ffdf', '#82aaff', '#ff8096', '#a0b2b2'),
    },
    'caesar.server.timeout': 15,
    'editor.semanticHighlighting.enabled': false,
  }));
  await initialize({...configuration(), ...languages(), ...model(), ...theme(), ...textmate()});
  await extension.setAsDefaultApi();
  const file = await monaco.editor.createModelReference(monaco.Uri.file('/playground.heyvl'), source);
  const documentModel = file.object.textEditorModel;
  if (!documentModel) throw new Error('Could not open the HeyVL document.');
  const narrow = window.matchMedia('(max-width: 519px)');
  let fullscreen = false;
  const appearance = (): monaco.editor.IEditorOptions => {
    const small = !fullscreen && (compact || narrow.matches);
    return {
      extraEditorClassName: small ? 'compact' : '',
      fontSize: fullscreen ? 20 : small ? 13 : 15,
      lineHeight: fullscreen ? 32 : small ? 22 : 24,
      padding: {top: small ? 16 : 20, bottom: 16},
      // Leave one digit of space between the widest line number and the status icon.
      lineNumbersMinChars: Math.max(3, String(documentModel.getLineCount()).length + 1),
      lineDecorationsWidth: small ? 2 : 6,
      cursorSmoothCaretAnimation: reducedMotion.matches ? 'off' : 'on',
      cursorBlinking: reducedMotion.matches ? 'solid' : 'smooth',
    };
  };
  const editor = monaco.editor.create(element, {
    model: documentModel,
    automaticLayout: true, minimap: {enabled: false}, glyphMargin: true,
    scrollBeyondLastLine: false, fontFamily: '"Source Code Pro", monospace',
    ...appearance(),
    scrollbar: {alwaysConsumeMouseWheel: false, verticalScrollbarSize: 9, useShadows: false},
    wordWrap: 'on', wrappingIndent: 'indent', renderLineHighlight: 'none',
    guides: {indentation: false}, overviewRulerBorder: false, hideCursorInOverviewRuler: true,
    ariaLabel: 'HeyVL program',
  });
  const updateAppearance = () => editor.updateOptions(appearance());
  narrow.addEventListener('change', updateAppearance);
  editor.onDidDispose(() => narrow.removeEventListener('change', updateAppearance));

  function present(active: boolean) {
    fullscreen = active;
    updateAppearance();
    editor.layout();
  }

  function updateMotion() {
    updateAppearance();
    for (const [key, value] of Object.entries(motionSettings())) {
      void updateSetting(key, value);
    }
  }
  reducedMotion.addEventListener('change', updateMotion);
  editor.onDidDispose(() => reducedMotion.removeEventListener('change', updateMotion));
  await document.fonts.ready;
  monaco.editor.remeasureFonts();
  const {createVerifier} = await import('./verifier');
  const client = createVerifier(extension.id);
  return {editor, client, model: documentModel, version, present};
}
