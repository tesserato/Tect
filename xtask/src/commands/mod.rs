mod build;
mod deps;
mod lint;
mod release;
mod run;
mod toolchain;
mod vscode;

use anyhow::Result;

use crate::cli::{Command, DepsCommand, ToolchainCommand};
use crate::context::ProjectContext;

pub fn run(context: &ProjectContext, command: Command) -> Result<()> {
    match command {
        Command::Build => build::run(context),
        Command::Lint { fix } => lint::run(context, fix),
        Command::Run { input, output } => run::run(context, input, output),
        Command::Vscode { command } => vscode::run(context, command),
        Command::Release { command } => release::run(context, command),
        Command::Deps { command } => match command {
            DepsCommand::Update => deps::update(context),
            DepsCommand::Upgrade {
                incompatible,
                dry_run,
            } => deps::upgrade(context, incompatible, dry_run),
        },
        Command::Toolchain { command } => match command {
            ToolchainCommand::Update => toolchain::run(context),
        },
    }
}
