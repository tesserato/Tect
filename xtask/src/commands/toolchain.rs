use anyhow::Result;

use crate::context::ProjectContext;
use crate::process::run as run_process;

/// Update rustup and the installed Rust toolchains.
pub fn run(context: &ProjectContext) -> Result<()> {
    run_process("rustup", ["update"], context.root())
}
