use anyhow::{Context, Result};

use crate::context::ProjectContext;
use crate::process::{capture, run as run_process};

/// Update the lockfile without changing manifest version requirements.
pub fn update(context: &ProjectContext) -> Result<()> {
    run_process("cargo", ["update"], context.root())
}

/// Upgrade manifest requirements with Cargo Edit, then refresh Cargo.lock.
pub fn upgrade(context: &ProjectContext, incompatible: bool, dry_run: bool) -> Result<()> {
    capture("cargo", ["upgrade", "--help"], context.root()).context(
        "Cargo Edit is required for dependency upgrades; install it with `cargo install cargo-edit`",
    )?;

    let mut args = vec!["upgrade", "--compatible", "allow"];
    if incompatible {
        args.extend(["--incompatible", "allow"]);
    }
    if dry_run {
        args.push("--dry-run");
    }

    run_process("cargo", args, context.root())?;

    if dry_run {
        return Ok(());
    }

    run_process("cargo", ["update"], context.root())
}
