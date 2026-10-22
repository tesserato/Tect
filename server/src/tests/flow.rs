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

/// The engine's errors, which are the only errors a well-formed source can have.
fn flow_errors(workspace: &crate::analyzer::Workspace) -> Vec<String> {
    messages(workspace, DiagnosticSeverity::ERROR)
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

#[test]
fn an_input_no_function_produces_says_so_and_says_how_the_flow_is_seeded() {
    let source = "\
constant Settings
variable Value
group G
G function First
    > Value
G function Second Value, Settings
    > Value
First
Second
";
    let errors = flow_errors(&simulate("never-produced", source));
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(errors[0].starts_with("Flow Error: Function 'Second' could not execute."));
    assert!(
        errors[0].contains("'Settings' is never produced by any function"),
        "{}",
        errors[0]
    );
    assert!(
        errors[0].contains("first step"),
        "the message should explain the seeding rule: {}",
        errors[0]
    );
}

#[test]
fn an_input_produced_only_later_is_not_called_never_produced() {
    let source = "\
variable Value
variable Other
group G
G function Make
    > Value
G function Use Value
    > Other
Use
Make
";
    // `Use` is the first step of the file, so its input is seeded and it runs: no error.
    assert_eq!(flow_errors(&simulate("seeded-first", source)), Vec::<String>::new());

    let late = "\
variable Value
variable Other
variable Third
group G
G function Make
    > Value
G function Start
    > Third
G function Use Value, Third
    > Other
Start
Use
Make
";
    let errors = flow_errors(&simulate("produced-later", late));
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(errors[0].contains("Missing inputs: [Value]"), "{}", errors[0]);
    assert!(
        !errors[0].contains("never produced"),
        "Value is produced by Make, only too late: {}",
        errors[0]
    );
}
