//! # MADRE HAIL - Command line tests: what `tect --version` and `--help` report

use crate::Cli;
use clap::CommandFactory;

#[test]
fn the_version_is_the_packages_own() {
    let command = Cli::command();
    assert_eq!(command.get_version(), Some(env!("CARGO_PKG_VERSION")));
}

#[test]
fn the_command_is_called_tect() {
    assert_eq!(Cli::command().get_name(), "tect");
}
