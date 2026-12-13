// The first message supplies caesar.wasm as a Uint8Array.
// Awaiting the same promise keeps incoming LSP messages in order while the module loads.
const port = typeof self === "undefined" ? require("node:worker_threads").parentPort : self;
let caesar;
port.onmessage = async ({ data }) => {
    try {
        if (!caesar) {
            caesar = createCaesar({ wasmBinary: data, port });
            await caesar;
            return;
        }
        const module = await caesar;
        module.ccall("caesar_message", null, ["string"], [JSON.stringify(data)]);
    } catch (error) {
        // Report rejected promises to the host through the worker's error event.
        setTimeout(() => { throw error; });
    }
};
