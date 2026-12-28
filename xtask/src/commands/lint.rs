use anyhow::Result;

use crate::context::ProjectContext;
use crate::process::run as run_process;

/// Run the repository's Rust quality checks.
pub fn run(context: &ProjectContext, fix: bool) -> Result<()> {
    if fix {
        run_process("cargo", ["fmt", "--all"], context.root())?;
        run_process(
            "cargo",
            [
                "fix",
                "--workspace",
                "--allow-dirty",
                "--allow-staged",
                "--all-targets",
            ],
            context.root(),
        )?;
    }

    run_process(
        "cargo",
        ["fmt", "--package", "xtask", "--", "--check"],
        context.root(),
    )?;
    run_process(
        "cargo",
        [
            "clippy",
            "--workspace",
            "--all-targets",
            "--",
            "-D",
            "warnings",
        ],
        context.root(),
    )?;
    run_process(
        "cargo",
        ["check", "--workspace", "--all-targets"],
        context.root(),
    )?;
    run_process(
        "cargo",
        ["test", "--workspace", "--all-targets"],
        context.root(),
    )
}
