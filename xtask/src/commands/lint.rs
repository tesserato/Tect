use anyhow::Result;

use crate::context::ProjectContext;
use crate::process::run;

/// Run the repository's Rust quality checks.
pub fn run(context: &ProjectContext, fix: bool) -> Result<()> {
    if fix {
        run("cargo", ["fmt", "--all"], context.root())?;
        run(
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

    run(
        "cargo",
        ["fmt", "--all", "--", "--check"],
        context.root(),
    )?;
    run(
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
    run(
        "cargo",
        ["check", "--workspace", "--all-targets"],
        context.root(),
    )?;
    run(
        "cargo",
        ["test", "--workspace", "--all-targets"],
        context.root(),
    )
}
