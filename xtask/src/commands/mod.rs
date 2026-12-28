mod build;
mod lint;
mod run;
mod vscode;

use anyhow::{bail, Result};

use crate::cli::{Command, DepsCommand, ReleaseCommand, ToolchainCommand, VscodeCommand};
use crate::context::ProjectContext;

pub fn run(context: &ProjectContext, command: Command) -> Result<()> {
    match command {
        Command::Build => build::run(context),
        Command::Lint { fix } => lint::run(context, fix),
        Command::Run { input, output } => run::run(context, input, output),
        Command::Vscode { command } => vscode::run(context, command),
        Command::Release { command } => match command {
            ReleaseCommand::Inspect
            | ReleaseCommand::Prepare
            | ReleaseCommand::Publish { .. } => bail!("the release tasks have not been migrated yet"),
        },
        Command::Deps { command } => match command {
            DepsCommand::Update => bail!("the dependency task has not been migrated yet"),
        },
        Command::Toolchain { command } => match command {
            ToolchainCommand::Update => bail!("the toolchain task has not been migrated yet"),
        },
    }
}
