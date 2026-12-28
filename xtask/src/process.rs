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

/// Capture a command's output while preserving a useful error when it cannot start or fails.
pub fn capture<I, S>(
    program: &str,
    args: I,
    working_directory: &Path,
) -> Result<std::process::Output>
where
    I: IntoIterator<Item = S>,
    S: AsRef<OsStr>,
{
    let output = Command::new(program)
        .args(args)
        .current_dir(working_directory)
        .output()
        .with_context(|| {
            format!(
                "failed to start '{program}' in {}",
                working_directory.display()
            )
        })?;

    if output.status.success() {
        Ok(output)
    } else {
        anyhow::bail!(
            "command '{program}' failed with exit status {}: {}",
            output
                .status
                .code()
                .map_or_else(|| "terminated by signal".to_owned(), |code| code.to_string()),
            String::from_utf8_lossy(&output.stderr).trim()
        )
    }
}
