# Caesar in a Web Worker

Run `node wasm/build.js` from the repository root with Node.js, CMake, Ninja, Python 3, libclang, Rust and an activated Emscripten SDK (tested with 7.0.5).
Install the Rust target with `rustup target add wasm32-unknown-emscripten`.
Set `CMAKE_BUILD_PARALLEL_LEVEL` to limit parallel compilation of Z3.

The build uses the Z3 revision in Cargo.lock and links the Caesar library into a single-threaded worker.
Serve the three files in `wasm/dist` together, including `Z3-LICENSE.txt`.

```js
const worker = new Worker("caesar.js");
const bytes = await (await fetch("caesar.wasm")).arrayBuffer();
worker.postMessage(new Uint8Array(bytes), [bytes]);
```

After the bytes, exchange LSP messages as JSON-RPC objects via `postMessage` and the worker's `message` event.
The worker queues messages while WebAssembly loads.
Pass verification flags as a string array in `initializationOptions.args`.

Z3 polls its timer during verification.
The worker handles one message at a time, so the host must terminate it to interrupt a running call.
The initialization result specifies the hard deadline for each verification in `caesarTimeoutMs`.
Start a new worker and synchronize the open documents again after termination.
