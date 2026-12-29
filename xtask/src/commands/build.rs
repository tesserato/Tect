use anyhow::Result;

use crate::context::ProjectContext;
use crate::process::{npm_executable, run as run_process};

/// Build and smoke-test the Rust CLI and VS Code extension.
pub fn run(context: &ProjectContext) -> Result<()> {
    run_process("cargo", ["test", "--package", "Tect"], context.root())?;
    run_process(
        "cargo",
        ["run", "--package", "Tect", "--", "--help"],
        context.root(),
    )?;

    let extension_dir = context.extension_dir();
    run_process(npm_executable(), ["ci"], &extension_dir)?;
    run_process(npm_executable(), ["run", "compile"], &extension_dir)
}
