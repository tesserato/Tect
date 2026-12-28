mod build;
mod run;

use std::path::PathBuf;

use anyhow::{bail, Result};

use crate::cli::{Command, DepsCommand, ReleaseCommand, ToolchainCommand, VscodeCommand};
use crate::context::ProjectContext;

pub fn run(context: &ProjectContext, command: Command) -> Result<()> {
    match command {
        Command::Build => build::run(context),
        Command::Run { input, output } => run::run(context, input, output),
        Command::Lint { .. } => bail!("the lint task has not been migrated yet"),
        Command::Vscode { command } => match command {
            VscodeCommand::BuildServer { .. }
            | VscodeCommand::StageBinary { .. }
            | VscodeCommand::Prepare
            | VscodeCommand::Compile
            | VscodeCommand::Package { .. }
            | VscodeCommand::Install { .. }
            | VscodeCommand::UpdateDeps => bail!("the VS Code tasks have not been migrated yet"),
        },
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

#[allow(dead_code)]
fn _keep_pathbuf_import_for_following_task_modules(_: PathBuf) {}
