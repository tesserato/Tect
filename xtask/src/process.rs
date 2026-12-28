use std::ffi::OsStr;
use std::path::Path;
use std::process::Command;

use anyhow::{Context, Result};

/// Run a native process without shell interpolation and propagate its exit status.
pub fn run<I, S>(program: &str, args: I, working_directory: &Path) -> Result<()>
where
    I: IntoIterator<Item = S>,
    S: AsRef<OsStr>,
{
    let mut command = Command::new(program);
    command
        .args(args)
        .current_dir(working_directory);

    eprintln!("> {:?}", command);
    let status = command
        .status()
        .with_context(|| format!("failed to start '{program}' in {}", working_directory.display()))?;

    if status.success() {
        Ok(())
    } else {
        anyhow::bail!(
            "command '{program}' failed with exit status {}",
            status
                .code()
                .map_or_else(|| "terminated by signal".to_owned(), |code| code.to_string())
        )
    }
}

pub fn npm_executable() -> &'static str {
    if cfg!(windows) {
        "npm.cmd"
    } else {
        "npm"
    }
}

pub fn npx_executable() -> &'static str {
    if cfg!(windows) {
        "npx.cmd"
    } else {
        "npx"
    }
}
