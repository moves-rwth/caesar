import {createRequire} from 'node:module';
import {readFileSync} from 'node:fs';
import {dirname} from 'node:path';
import {defineConfig} from 'vite';

const fromExtension = createRequire(new URL('../../vscode-ext/package.json', import.meta.url));

export default defineConfig({
  base: '/heyvl-editor/',
  resolve: {
    dedupe: ['vscode'],
    alias: {'vscode-oniguruma': dirname(fromExtension.resolve('vscode-oniguruma/package.json'))},
  },
  build: {
    target: 'esnext',
    outDir: '../static/heyvl-editor',
    emptyOutDir: true,
    // Standalone Monaco has no editor groups for the workbench to save as working sets.
    rolldownOptions: {
      treeshake: {
        moduleSideEffects: [{test: /\/folderLocationWorkingSets\.contribution\.js$/, sideEffects: false}],
      },
    },
  },
  worker: {format: 'es'},
  plugins: [{
    name: 'z3-license',
    generateBundle() {
      const license = new URL('../../wasm/dist/Z3-LICENSE.txt', import.meta.url);
      this.emitFile({type: 'asset', fileName: 'Z3-LICENSE.txt', source: readFileSync(license)});
    },
  }],
});
