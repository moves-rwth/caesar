# The Deductive Verifier *Caesar* for VSCode

This is the VSCode extension for the [Caesar deductive verifier](https://www.caesarverifier.org).
Caesar is a verifier for probabilistic and quantitative programs and thus supports reasoning about quantitative specifications such as "the expected runtime is at most `2x`".
Caesar uses the *HeyVL* language as its quantitative *intermediate verification language* (IVL).
This VSCode extension recognizes the `.heyvl` file extension.

You can find more information about Caesar and HeyVL on the website: https://www.caesarverifier.org/.

On the website, you can also download the Caesar command-line binary for more advanced use cases that are not included in this VSCode extension.

![Caesar Verifier](vscode-ext/images/vc-demo.png)

## Getting Started Walkthrough

In VS Code for the Web, open a HeyVL file and run **Caesar: Verify** from the command palette.
The extension runs Caesar and Z3 locally in a browser worker.
You can also verify an unsaved document by setting its language mode to HeyVL.

On desktop, the extension opens a walkthrough on first startup to guide you through the installation.

If this does not happen for you after installation, you can open the guide with the command `Caesar: Show Getting Started`.
The command palette can be opened with Shift + Command + P (Mac) / Ctrl + Shift + P (Windows/Linux).

## Features

 * Syntax highlighting and language configuration for HeyVL.
 * Snippets for HeyVL.
 * Reference hovers for HeyVL language tokens, available without the server.
 * Verify HeyVL files on file save or on command.
 * Verification errors and successes are shown in the gutter via icons.
 * Diagnostics such as errors or warnings are shown in the code and in the "Problems" menu in VSCode.
 * Inline explanations of computed verification conditions.
 * Automatic installation and updating of the native Caesar server on desktop.

## Requirements

The web extension bundles the verifier and requires a browser with WebAssembly exception handling.
The browser limits available memory.
Storm, file exports, and the native memory monitor require the desktop version.

The desktop extension needs a native Caesar binary.
See [installation instructions](https://www.caesarverifier.org/docs/getting-started/installation) for more information.

We provide binaries for MacOS (ARM and x86-64), Windows (x86-64), and Debian/Linux (x86-64).

## Extension Settings

You can find Caesar's settings in the settings menu in the "Caesar" section.

## Known Issues

This is a very new VSCode extension for Caesar.
If you encounter any issues, [feel free to open an issue](https://github.com/moves-rwth/caesar/issues).

## Release Notes

On Github, we have a list of all of [Caesar's releases](https://github.com/moves-rwth/caesar/releases) along with binaries.
