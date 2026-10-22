//! # MADRE HAIL - Analyzer tests: symbol resolution across imported files

use super::common::{analyze_files, messages};
use tower_lsp::lsp_types::DiagnosticSeverity;

#[test]
fn a_group_declared_in_an_imported_file_is_usable_in_the_importing_one() {
    let workspace = analyze_files(
        "imported-group",
        &[
            ("lib.tect", "group Storage
variable Record
"),
            (
                "root.tect",
                "import \"./lib.tect\"
Storage function Load
    > Record
Load
",
            ),
        ],
        "root.tect",
    );
    assert_eq!(
        messages(&workspace, DiagnosticSeverity::ERROR),
        Vec::<String>::new()
    );
}

#[test]
fn a_group_used_before_any_file_declares_it_is_still_an_error() {
    let workspace = analyze_files(
        "undeclared-group",
        &[("root.tect", "Storage function Load
Load
")],
        "root.tect",
    );
    assert_eq!(
        messages(&workspace, DiagnosticSeverity::ERROR),
        vec!["Undefined group: 'Storage'".to_string()]
    );
}
