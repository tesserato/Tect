//! Command line tests: what `tect --version` and `--help` report

use crate::{Cli, Commands};
use clap::{CommandFactory, Parser};

#[test]
fn the_version_is_the_packages_own() {
    let command = Cli::command();
    assert_eq!(command.get_version(), Some(env!("CARGO_PKG_VERSION")));
}

#[test]
fn the_command_is_called_tect() {
    assert_eq!(Cli::command().get_name(), "tect");
}

#[test]
fn build_accepts_repeated_collection_size_options() {
    let cli = Cli::try_parse_from([
        "tect",
        "build",
        "model.tect",
        "-o",
        "graph.json",
        "--collection-size",
        "Paragraphs:0:Paragraph=3",
        "--collection-size",
        "Annotations:1:Annotation=4",
    ]).expect("collection-size options should parse");

    match cli.command {
        Some(Commands::Build { collection_sizes, .. }) => {
            assert_eq!(collection_sizes, vec![
                "Paragraphs:0:Paragraph=3",
                "Annotations:1:Annotation=4",
            ]);
        }
        _ => panic!("expected the build command"),
    }
}

#[test]
fn collection_size_metadata_resolves_against_output_contracts() {
    let workspace = super::common::analyze_files(
        "collection-size-cli",
        &[(
            "root.tect",
            "variable Paragraph\nfunction main\n    > [Paragraph]\n",
        )],
        "root.tect",
    );
    let specifications = vec!["main:0:Paragraph=3".to_string()];
    let cardinalities = crate::parse_collection_sizes(&specifications, &workspace.structure)
        .expect("valid collection size should resolve");
    let source = crate::engine::CollectionSource {
        producer_uid: crate::models::hash_name("main"),
        branch_index: 0,
        artifact_uid: crate::models::hash_name("Paragraph"),
    };

    assert_eq!(cardinalities.get(&source), Some(&3));
}
