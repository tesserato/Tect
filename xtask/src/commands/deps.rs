use anyhow::Result;

use crate::context::ProjectContext;
use crate::process::run as run_process;

/// Upgrade Rust dependency requirements and refresh the workspace lockfile.
pub fn run(context: &ProjectContext) -> Result<()> {
    run_process("cargo", ["upgrade", "-i", "allow"], context.root())?;
    run_process("cargo", ["update"], context.root())
}
