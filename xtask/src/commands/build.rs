use anyhow::Result;

use crate::context::ProjectContext;
use crate::process::{npm_executable, run};

/// Build and smoke-test the Rust CLI and VS Code extension.
pub fn run_build(context: &ProjectContext) -> Result<()> {
    run("cargo", ["test", "--package", "Tect"], context.root())?;
    run(
        "cargo",
        ["run", "--package", "Tect", "--", "--help"],
        context.root(),
    )?;

    let extension_dir = context.extension_dir();
    run(npm_executable(), ["ci"], &extension_dir)?;
    run(npm_executable(), ["run", "compile"], &extension_dir)
}

pub fn run(context: &ProjectContext) -> Result<()> {
    run_build(context)
}
