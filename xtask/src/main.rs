mod cli;
mod commands;
mod context;
mod process;

fn main() -> anyhow::Result<()> {
    cli::run()
}
