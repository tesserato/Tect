use std::path::PathBuf;

use anyhow::{Context, Result};

use crate::context::ProjectContext;
use crate::process::run as run_process;

/// Generate an architecture diagram through the public Tect CLI.
pub fn run(context: &ProjectContext, input: PathBuf, output: PathBuf) -> Result<()> {
    let input = context.resolve(&input);
    let output = context.resolve(&output);

    if !input.is_file() {
        anyhow::bail!("input Tect file does not exist: {}", input.display());
    }

    let input_arg = input
        .to_str()
        .context("input path is not valid UTF-8")?
        .to_owned();
    let output_arg = output
        .to_str()
        .context("output path is not valid UTF-8")?
        .to_owned();

    run_process(
        "cargo",
        [
            "run".to_owned(),
            "--package".to_owned(),
            "Tect".to_owned(),
            "--".to_owned(),
            "build".to_owned(),
            input_arg,
            "--output".to_owned(),
            output_arg,
        ],
        context.root(),
    )
}
