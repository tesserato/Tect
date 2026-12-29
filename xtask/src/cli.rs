use std::path::PathBuf;

use anyhow::Result;
use clap::{CommandFactory, Parser, Subcommand};

use crate::commands;
use crate::context::ProjectContext;

#[derive(Debug, Parser)]
#[command(name = "xtask", about = "Tect development and maintenance tasks")]
struct Cli {
    #[command(subcommand)]
    command: Option<Command>,
}

#[derive(Debug, Subcommand)]
pub(crate) enum Command {
    /// Build and smoke-test the Rust CLI and VS Code extension.
    Build,
    /// Run workspace formatting, linting, compilation and tests.
    Lint {
        /// Apply formatting and automatic Rust fixes before checking.
        #[arg(long)]
        fix: bool,
    },
    /// Build an architecture diagram using the Tect CLI.
    Run {
        #[arg(long, value_name = "PATH", default_value = "examples/dsbg.tect")]
        input: PathBuf,
        #[arg(long, value_name = "PATH", default_value = "architecture.html")]
        output: PathBuf,
    },
    /// Manage the VS Code extension.
    Vscode {
        #[command(subcommand)]
        command: VscodeCommand,
    },
    /// Inspect, prepare and publish a Tect crate release.
    Release {
        #[command(subcommand)]
        command: ReleaseCommand,
    },
    /// Update Rust dependencies.
    Deps {
        #[command(subcommand)]
        command: DepsCommand,
    },
    /// Update the installed Rust toolchain.
    Toolchain {
        #[command(subcommand)]
        command: ToolchainCommand,
    },
}

#[derive(Debug, Subcommand)]
#[command(rename_all = "kebab-case")]
pub(crate) enum VscodeCommand {
    /// Build the Tect server for a Rust target.
    BuildServer {
        #[arg(long, value_name = "TRIPLE")]
        target: String,
    },
    /// Stage a previously built server binary in the extension.
    StageBinary {
        #[arg(long, value_name = "TRIPLE")]
        target: String,
        #[arg(long, value_name = "PATH")]
        source: Option<PathBuf>,
    },
    /// Prepare license and packaging assets.
    Prepare,
    /// Compile the VS Code extension.
    Compile,
    /// Package a VSIX for the host or specified Rust target.
    Package {
        #[arg(long, value_name = "TRIPLE")]
        target: Option<String>,
    },
    /// Install an existing VSIX into the local VS Code installation.
    Install {
        #[arg(long, value_name = "PATH")]
        vsix: Option<PathBuf>,
    },
    /// Upgrade extension dependencies.
    UpdateDeps,
}

#[derive(Debug, Subcommand)]
pub(crate) enum ReleaseCommand {
    /// List the files included in the crate package.
    Inspect,
    /// Validate the Git state and build a package without publishing.
    Prepare,
    /// Publish and tag a release after confirming its exact version.
    Publish {
        #[arg(long, value_name = "VERSION")]
        confirm_version: String,
    },
}

#[derive(Debug, Subcommand)]
pub(crate) enum DepsCommand {
    /// Update locked dependency versions within the existing manifest requirements.
    Update,
    /// Upgrade dependency requirements in Cargo.toml using Cargo Edit.
    Upgrade {
        /// Also allow semver-incompatible (potentially breaking) versions.
        #[arg(long)]
        incompatible: bool,
        /// Preview manifest changes without modifying Cargo.toml or Cargo.lock.
        #[arg(long)]
        dry_run: bool,
    },
}

#[derive(Debug, Subcommand)]
pub(crate) enum ToolchainCommand {
    /// Update rustup and the installed Rust toolchains.
    Update,
}

pub fn run() -> Result<()> {
    let cli = Cli::parse();
    let Some(command) = cli.command else {
        Cli::command().print_help()?;
        println!();
        return Ok(());
    };

    let context = ProjectContext::discover()?;
    commands::run(&context, command)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn accepts_missing_subcommand_for_help_output() {
        let cli = Cli::try_parse_from(["xtask"]).unwrap();
        assert!(cli.command.is_none());
    }

    #[test]
    fn parses_dependency_update_as_a_separate_command() {
        let cli = Cli::try_parse_from(["xtask", "deps", "update"]).unwrap();
        assert!(matches!(
            cli.command,
            Some(Command::Deps {
                command: DepsCommand::Update
            })
        ));
    }

    #[test]
    fn parses_incompatible_dependency_upgrade() {
        let cli = Cli::try_parse_from(["xtask", "deps", "upgrade", "--incompatible"]).unwrap();
        assert!(matches!(
            cli.command,
            Some(Command::Deps {
                command: DepsCommand::Upgrade {
                    incompatible: true,
                    dry_run: false
                }
            })
        ));
    }

    #[test]
    fn parses_dependency_upgrade_dry_run() {
        let cli = Cli::try_parse_from(["xtask", "deps", "upgrade", "--dry-run"]).unwrap();
        assert!(matches!(
            cli.command,
            Some(Command::Deps {
                command: DepsCommand::Upgrade {
                    incompatible: false,
                    dry_run: true
                }
            })
        ));
    }

    #[test]
    fn dependency_upgrade_defaults_to_compatible_versions() {
        let cli = Cli::try_parse_from(["xtask", "deps", "upgrade"]).unwrap();
        assert!(matches!(
            cli.command,
            Some(Command::Deps {
                command: DepsCommand::Upgrade {
                    incompatible: false,
                    dry_run: false
                }
            })
        ));
    }

    #[test]
    fn parses_nested_vscode_package_command() {
        let cli = Cli::try_parse_from(["xtask", "vscode", "package"]).unwrap();
        assert!(matches!(
            cli.command,
            Some(Command::Vscode {
                command: VscodeCommand::Package { target: None }
            })
        ));
    }

    #[test]
    fn parses_explicit_run_paths() {
        let cli = Cli::try_parse_from([
            "xtask",
            "run",
            "--input",
            "examples/dsbg.tect",
            "--output",
            "out.html",
        ])
        .unwrap();
        assert!(matches!(
            cli.command,
            Some(Command::Run { input, output })
                if input.to_str() == Some("examples/dsbg.tect")
                    && output.to_str() == Some("out.html")
        ));
    }
}
