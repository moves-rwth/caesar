const esbuild = require("esbuild");
const fs = require("node:fs");
const path = require("node:path");

const production = process.argv.includes("--production");
const watch = process.argv.includes("--watch");
const web = process.argv.includes("--web");

async function bundle(options) {
    const buildOptions = {
        bundle: true,
        external: ["vscode"],
        minify: production,
        sourcemap: true,
        logLevel: "info",
        ...options,
    };
    if (watch) {
        const context = await esbuild.context(buildOptions);
        await context.watch();
        return;
    }
    await esbuild.build(buildOptions);
}

async function run() {
    fs.mkdirSync("dist", { recursive: true });
    fs.copyFileSync(require.resolve("vscode-oniguruma/release/onig.wasm"), "dist/onig.wasm");
    if (!web) {
        await bundle({
            entryPoints: ["src/extension.ts"],
            platform: "node",
            target: "node18",
            outfile: "dist/extension.js",
        });
    }
    if (web || production) {
        const wasmDir = path.resolve(__dirname, "../wasm/dist");
        fs.copyFileSync(path.join(wasmDir, "caesar.js"), "dist/worker.js");
        for (const file of ["caesar.wasm", "Z3-LICENSE.txt"]) {
            fs.copyFileSync(path.join(wasmDir, file), path.join("dist", file));
        }
        await bundle({
            entryPoints: ["src/webExtension.ts"],
            platform: "browser",
            format: "cjs",
            outfile: "dist/webExtension.js",
        });
    }
}

run().catch(error => {
    console.error(error);
    process.exitCode = 1;
});
