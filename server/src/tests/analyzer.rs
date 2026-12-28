//! Analyzer tests: root entry point and symbol resolution across imports.

use super::common::{analyze_files, messages};
use tower_lsp::lsp_types::DiagnosticSeverity;

#[test]
fn a_group_declared_in_an_imported_file_is_usable_in_the_root_main() {
    let workspace = analyze_files(
        "imported-group",
        &[
            ("lib.tect", "group Storage\nvariable Record\n"),
            (
                "root.tect",
                "import \"./lib.tect\"\nStorage function main\n    > Record next Load\nStorage function Load Record\n    > Record\n",
            ),
        ],
        "root.tect",
    );
    assert_eq!(
        messages(&workspace, DiagnosticSeverity::ERROR),
        Vec::<String>::new()
    );
    assert_eq!(workspace.structure.entrypoint.as_deref(), Some("main"));
}

#[test]
fn a_group_used_before_any_file_declares_it_is_still_an_error() {
    let workspace = analyze_files(
        "undeclared-group",
        &[("root.tect", "variable Output\nStorage function main\n    > Output\n")],
        "root.tect",
    );
    assert_eq!(
        messages(&workspace, DiagnosticSeverity::ERROR),
        vec!["Undefined group: 'Storage'".to_string()]
    );
}

#[test]
fn the_root_architecture_requires_main() {
    let workspace = analyze_files(
        "missing-main",
        &[("root.tect", "variable Value\nfunction Produce\n    > Value\n")],
        "root.tect",
    );
    assert_eq!(workspace.structure.entrypoint, None);
    assert!(messages(&workspace, DiagnosticSeverity::ERROR)
        .iter()
        .any(|message| message.starts_with("Missing entry point")));
}

#[test]
fn imported_main_cannot_be_used_as_the_root_entrypoint() {
    let workspace = analyze_files(
        "imported-main",
        &[
            ("lib.tect", "function main\n    > Value\nvariable Value\n"),
            ("root.tect", "import \"./lib.tect\"\n"),
        ],
        "root.tect",
    );
    assert_eq!(workspace.structure.entrypoint, None);
    assert!(messages(&workspace, DiagnosticSeverity::ERROR)
        .iter()
        .any(|message| message.contains("must be defined in the root architecture file")));
}
