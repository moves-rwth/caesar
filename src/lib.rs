//! Caesar's verification engine and its command-line and language server interfaces.

// clippy (correctly) tells us that we can sometimes elide lifetimes, but many
// of these cases make the declarations way more clear than with implicit
// lifetimes.
#![allow(clippy::needless_lifetimes)]

mod ast;
mod depgraph;
mod driver;
mod front;
mod intrinsic;
mod mc;
mod opt;
mod pretty;
mod procs;
mod proof_rules;
mod resource_limits;
mod servers;
mod slicing;
mod smt;
mod timing;
mod tyctx;
mod util;
mod vc;
mod version;
#[cfg(target_os = "emscripten")]
mod wasm;

pub use driver::commands::CaesarCli;
pub use servers::{LanguageServer, ServerError};
