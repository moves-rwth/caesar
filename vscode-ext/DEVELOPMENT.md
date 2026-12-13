# VS Code extension development

Use Node.js 24 and Yarn 1.22, matching CI.
Install dependencies from the repository root with the following commands.

```sh
cd vscode-ext
yarn install --frozen-lockfile
```

## Debugging on desktop

Open the repository root in VS Code, select **Run VSCode Extension (Bundled)**, and press F5.
The launch task bundles the extension and watches for changes.
Open a `.heyvl` file in the Extension Development Host to activate it.
Set breakpoints in `vscode-ext/src` and restart the debug session to load rebuilt code after edits.

The desktop extension uses the native Caesar server.
Desktop development and `yarn test` do not require Emscripten.

## Running in the browser

The web extension runs Caesar and Z3 in a worker using VS Code's browser language client.
The worker uses single-threaded WebAssembly and Z3's polling timer.
The extension can terminate the worker if a request exceeds the hard deadline or another verification supersedes it.

To build the verifier, install Rust, CMake, Ninja, Python 3, libclang and the Emscripten SDK.
The following commands assume an SDK checkout at `$HOME/emsdk`.
Run them in `vscode-ext`.

```sh
rustup target add wasm32-unknown-emscripten
"$HOME/emsdk/emsdk" install 7.0.5
"$HOME/emsdk/emsdk" activate 7.0.5
source "$HOME/emsdk/emsdk_env.sh"
yarn build:wasm
yarn bundle:web
yarn serve:web
```

Open [the local VS Code workbench](http://localhost:3848), open `geometric-runtime.heyvl` in the Explorer, and run **Caesar: Verify**.
The test workspace starts with the files in `website/static/examples` and keeps edits in memory.
The first launch downloads VS Code for the Web and its test runner.

`yarn build:wasm` runs the [standalone worker build](../wasm/README.md).
`yarn bundle:web` copies the worker, WebAssembly module and Z3 license from `wasm/dist` into the extension.

After changing Rust code, rerun `yarn build:wasm` and `yarn bundle:web`.
For TypeScript changes, rerun just `yarn bundle:web` and reload the page.

## Checks and packaging

Run these commands in `vscode-ext`.

| Command | Purpose |
| --- | --- |
| `yarn verify` | Type-check and lint. |
| `yarn test` | Verify, bundle, and run desktop tests in a downloaded VS Code instance. |
| `yarn test:web` | Build and test the extension in headless Chromium with VS Code for the Web on port 3847. |
| `yarn package` | Build the verifier and both production bundles, then package them in one VSIX. |

The desktop extension supports VS Code 1.87 and its Node.js 18 runtime.
The browser tests and packaging commands require the WebAssembly build environment above.
