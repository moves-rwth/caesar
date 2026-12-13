// Build the same Z3 revision as the native verifier, but without pthreads.
// Run from an environment with emsdk activated and the Rust target installed.
const { execFileSync } = require("node:child_process");
const fs = require("node:fs");
const path = require("node:path");

const root = path.resolve(__dirname, "..");
const target = "wasm32-unknown-emscripten";
const features = ["--locked", "--no-default-features", "--features", "datatype-fuel"];
const metadata = JSON.parse(execFileSync("cargo", [
    "metadata", "--format-version", "1", "--filter-platform", target, ...features,
], { cwd: root, maxBuffer: 32 * 1024 * 1024 }));
const z3Sys = metadata.packages.find(pkg => pkg.name === "z3-sys");
const z3 = path.join(path.dirname(z3Sys.manifest_path), "z3");
const buildDir = path.join(metadata.target_directory, target);
// CMake records the absolute source directory, which changes with the Git pin.
const z3Revision = z3Sys.source?.split("#")[1] ?? "local";
const z3Build = path.join(buildDir, "z3", z3Revision);

function run(command, args, env = {}) {
    execFileSync(command, args, {
        cwd: root, env: { ...process.env, ...env }, stdio: "inherit",
    });
}

run("emcmake", [
    "cmake", "-G", "Ninja", "-S", z3, "-B", z3Build,
    "-DCMAKE_BUILD_TYPE=Release",
    "-DCMAKE_CXX_FLAGS_RELEASE=-O2 -DNDEBUG -fwasm-exceptions",
    "-DBUILD_SHARED_LIBS=OFF",
    "-DZ3_SINGLE_THREADED=ON",
    "-DZ3_POLLING_TIMER=ON",
    "-DZ3_API_LOG_SYNC=OFF",
    "-DZ3_BUILD_EXECUTABLE=OFF",
    "-DZ3_BUILD_TEST_EXECUTABLES=OFF",
]);
run("cmake", ["--build", z3Build, "--target", "libz3"]);

// Build an archive so Emscripten can link the library without the CLI entry point.
run("cargo", [
    "rustc", ...features, "--release", "--target", target, "--lib", "--crate-type=staticlib",
], {
    Z3_SYS_Z3_HEADER: path.join(z3, "src/api/z3.h"),
    Z3_NO_PKG_CONFIG: "1",
    CXXSTDLIB: "",
});

const out = path.join(__dirname, "dist");
fs.mkdirSync(out, { recursive: true });
run("em++", [
    "--no-entry", "-fwasm-exceptions",
    path.join(buildDir, "release/libcaesar.a"),
    path.join(z3Build, "libz3.a"),
    "-sALLOW_MEMORY_GROWTH=1",
    "-sSTACK_SIZE=16777216",
    "-sINITIAL_MEMORY=67108864",
    "-sINCOMING_MODULE_JS_API=wasmBinary",
    "-sMODULARIZE=1",
    "-sEXPORT_NAME=createCaesar",
    "-sEXPORTED_RUNTIME_METHODS=ccall",
    "-sEXPORTED_FUNCTIONS=_caesar_message",
    "-sDYNAMIC_EXECUTION=0",
    "-sENVIRONMENT=worker,node",
    "--js-library", path.join(__dirname, "post-message.js"),
    "--extern-post-js", path.join(__dirname, "worker.js"),
    "-O2", "-o", path.join(out, "caesar.js"),
]);
fs.copyFileSync(path.join(z3, "LICENSE.txt"), path.join(out, "Z3-LICENSE.txt"));
