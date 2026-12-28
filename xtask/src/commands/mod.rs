mod build;
mod deps;
mod lint;
mod release;
mod run;
mod vscode;
mod toolchain;

use anyhow::{bail, Result};

use crate::cli::{Command, DepsCommand, ReleaseCommand, ToolchainCommand, VscodeCommand};
use crate::context::ProjectContext;

pub fn run(context: &ProjectContext, command: Command) -> Result<()> {
    match command {
        Command::Build => build::run(context),
        Command::Lint { fix } => lint::run(context, fix),
        Command::Run { input, output } => run::run(context, input, output),
        Command::Vscode { command } => vscode::run(context, command),
        Command::Release { command } => release::run(context, command),
        Command::Deps { command } => match command {
            DepsCommand::Update => deps::run(context),
        },
        Command::Toolchain { command } => match command {
            ToolchainCommand::Update => toolchain::run(context),
        },
    }
}
