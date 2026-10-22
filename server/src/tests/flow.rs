//! # MADRE HAIL - Flow simulation tests: diagnostics the engine reports

use super::common::{analyze_files, messages};
use crate::engine::Flow;
use tower_lsp::lsp_types::DiagnosticSeverity;

/// Simulates `source` and returns the analyzer's and the engine's diagnostics together.
fn simulate(label: &str, source: &str) -> crate::analyzer::Workspace {
    let mut workspace = analyze_files(label, &[("root.tect", source)], "root.tect");
    let mut flow = Flow::new(true);
    flow.simulate(&workspace.structure);
    workspace.structure.diagnostics.extend(flow.diagnostics);
    workspace
}

#[test]
fn an_unhandled_error_is_reported_once_however_many_branches_carry_it() {
    // `Fork` splits every branch in two, so `Fail`'s error reaches the end in two of them.
    let source = "\
variable Value
variable Left
variable Right
error Broken
group G
G function Fail
    > Value
    | Broken
G function Fork
    > Left
    > Right
Fail
Fork
";
    let workspace = simulate("unhandled-once", source);
    let unhandled: Vec<String> = messages(&workspace, DiagnosticSeverity::WARNING)
        .into_iter()
        .filter(|m| m.starts_with("Unhandled Error"))
        .collect();
    assert_eq!(
        unhandled,
        vec![
            "Unhandled Error: 'Broken' is produced by 'Fail' but never consumed (rescued)."
                .to_string()
        ]
    );
}
