//! Graph-driven execution tests.

use super::common::{analyze_files, messages};
use crate::engine::{Flow, FlowStatus};
use crate::models::EdgeRelation;
use tower_lsp::lsp_types::DiagnosticSeverity;

fn simulate(label: &str, source: &str) -> (crate::analyzer::Workspace, Flow) {
    let mut workspace = analyze_files(label, &[("root.tect", source)], "root.tect");
    let mut flow = Flow::new(true);
    flow.simulate(&workspace.structure);
    workspace.structure.diagnostics.extend(flow.diagnostics.clone());
    (workspace, flow)
}

fn errors(workspace: &crate::analyzer::Workspace) -> Vec<String> {
    messages(workspace, DiagnosticSeverity::ERROR)
}

#[test]
fn branch_specific_next_targets_are_independent() {
    let source = "\
variable Start
variable Left
variable Right
variable LeftResult
variable RightResult
function main
    > Start next First
function First Start
    > Left next LeftEnd
    | Right next RightEnd
function LeftEnd Left
    > LeftResult
function RightEnd Right
    > RightResult
";
    let (workspace, flow) = simulate("branch-next", source);
    assert!(errors(&workspace).is_empty(), "{:?}", errors(&workspace));
    let first = workspace.structure.catalog["First"].uid;
    let left = workspace.structure.catalog["LeftEnd"].uid;
    let right = workspace.structure.catalog["RightEnd"].uid;
    assert!(flow.edges.iter().any(|edge| edge.from_node_uid == first && edge.to_node_uid == left && edge.relation == EdgeRelation::ControlFlow));
    assert!(flow.edges.iter().any(|edge| edge.from_node_uid == first && edge.to_node_uid == right && edge.relation == EdgeRelation::ControlFlow));
}

#[test]
fn inferred_dependencies_do_not_depend_on_declaration_order() {
    let source = "\
variable Input
variable Intermediate
variable Output
function Use Intermediate
    > Output
function Make Input
    > Intermediate
function main Input
    > Input next Make
";
    let (workspace, flow) = simulate("source-order-independent", source);
    assert!(errors(&workspace).is_empty(), "{:?}", errors(&workspace));
    let make = workspace.structure.catalog["Make"].uid;
    let use_fn = workspace.structure.catalog["Use"].uid;
    assert!(flow.edges.iter().any(|edge| edge.from_node_uid == make && edge.to_node_uid == use_fn && edge.relation == EdgeRelation::DataFlow));
}

#[test]
fn repeated_execution_state_is_reported_as_incomplete() {
    let source = "\
variable Tick
function main
    > Tick next Loop
function Loop Tick
    > Tick next Loop
";
    let (workspace, flow) = simulate("cyclic-execution", source);
    assert_eq!(flow.status, FlowStatus::Incomplete);
    assert!(messages(&workspace, DiagnosticSeverity::WARNING).iter().any(|message| message.starts_with("Analysis incomplete")));
}

#[test]
fn missing_inputs_are_reported_without_source_order_seeding() {
    let source = "\
constant Settings
variable Value
variable Result
function main
    > Value next Use
function Use Value, Settings
    > Result
";
    let (workspace, _) = simulate("missing-main-input", source);
    let diagnostics = errors(&workspace);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert!(diagnostics[0].contains("Function 'Use' is blocked"), "{}", diagnostics[0]);
    assert!(diagnostics[0].contains("'Settings' never produced by any function"), "{}", diagnostics[0]);
}

#[test]
fn unhandled_errors_are_reported_once_for_each_origin() {
    let source = "\
variable Value
variable Left
variable Right
error Broken
function main
    > Value next Fail
function Fail Value
    > Value next Fork
    | Broken
function Fork Value
    > Left
    | Right
";
    let (workspace, _) = simulate("unhandled-error", source);
    let unhandled: Vec<String> = messages(&workspace, DiagnosticSeverity::WARNING).into_iter().filter(|message| message.starts_with("Unhandled Error")).collect();
    assert_eq!(unhandled, vec!["Unhandled Error: 'Broken' is produced by 'Fail' but never consumed (rescued)."]);
}

#[test]
fn converging_sibling_paths_are_not_mistaken_for_a_cycle() {
    let source = "\
variable Input
variable Shared
variable Result
function main Input
    > Shared next Left
    | Shared next Right
function Left Shared
    > Result next Join
function Right Shared
    > Result next Join
function Join Result
";
    let (_, flow) = simulate("converging-paths", source);
    assert_eq!(flow.status, FlowStatus::Complete);
}

#[test]
fn the_analysis_budget_preserves_the_entire_pending_frontier() {
    let source = "\
variable Start
variable Left
variable Right
variable LeftResult
variable RightResult
function main
    > Start next First
function First Start
    > Left next LeftEnd
    | Right next RightEnd
function LeftEnd Left
    > LeftResult
function RightEnd Right
    > RightResult
";
    let mut workspace = analyze_files("budget-frontier", &[("root.tect", source)], "root.tect");
    assert_eq!(
        workspace.structure.entrypoint.as_deref(),
        Some("main"),
        "catalog={:?}; diagnostics={:?}",
        workspace.structure.catalog.keys().collect::<Vec<_>>(),
        workspace.structure.diagnostics.iter().map(|d| d.message.clone()).collect::<Vec<_>>()
    );
    let main = workspace.structure.catalog.get("main").expect("main must be analyzed");
    assert_eq!(main.produces.len(), 1, "main IR: {main:#?}");
    assert_eq!(main.produces[0].len(), 1, "main output IR: {main:#?}");
    assert_eq!(main.produces[0][0].kind.name(), "Start");
    assert_eq!(workspace.structure.catalog["LeftEnd"].consumes[0].kind.name(), "Left");
    assert_eq!(workspace.structure.catalog["RightEnd"].consumes[0].kind.name(), "Right");
    let mut flow = Flow::new(true).with_max_transitions(2);
    flow.simulate(&workspace.structure);
    workspace.structure.diagnostics.extend(flow.diagnostics.clone());
    assert_eq!(flow.status, FlowStatus::Incomplete);
    assert_eq!(flow.pools.len(), 2, "both pending branch states must be retained");
}

#[test]
fn explicit_next_constrains_execution_without_removing_data_edges() {
    let source = "\
variable Input
variable Routed
variable ExplicitResult
variable InferredResult
function main Input
    > Routed next Explicit
function Inferred Routed
    > InferredResult
function Explicit Routed
    > ExplicitResult
";
    let (workspace, flow) = simulate("explicit-next-constraint", source);
    assert!(errors(&workspace).is_empty(), "{:?}", errors(&workspace));
    let main = workspace.structure.catalog["main"].uid;
    let inferred = workspace.structure.catalog["Inferred"].uid;
    let explicit = workspace.structure.catalog["Explicit"].uid;
    assert!(flow.edges.iter().any(|edge| edge.from_node_uid == main && edge.to_node_uid == inferred && edge.relation == EdgeRelation::DataFlow));
    assert!(flow.edges.iter().any(|edge| edge.from_node_uid == main && edge.to_node_uid == explicit && edge.relation == EdgeRelation::ControlFlow));
    let produced: Vec<String> = flow.pools.iter().flat_map(|pool| pool.variables.iter().map(|token| token.kind.name().to_string())).collect();
    assert!(produced.contains(&"ExplicitResult".to_string()), "{produced:?}");
    assert!(!produced.contains(&"InferredResult".to_string()), "an explicit next must constrain this branch: {produced:?}");
    assert_eq!(flow.status, FlowStatus::Complete);
}

#[test]
fn absent_next_explores_all_runnable_inferred_successors() {
    let source = "\
variable Input
variable Shared
variable LeftResult
variable RightResult
function UseRight Shared
    > RightResult
function UseLeft Shared
    > LeftResult
function Produce Input
    > Shared
function main Input
    > Input next Produce
";
    let (workspace, flow) = simulate("inferred-fan-out", source);
    assert!(errors(&workspace).is_empty(), "{:?}", errors(&workspace));
    assert_eq!(flow.status, FlowStatus::Complete);
    assert!(flow.pools.iter().any(|pool| pool.variables.iter().any(|token| token.kind.name() == "LeftResult")));
    assert!(flow.pools.iter().any(|pool| pool.variables.iter().any(|token| token.kind.name() == "RightResult")));
}

#[test]
fn missing_main_makes_graph_analysis_blocked() {
    let mut workspace = analyze_files(
        "flow-without-main",
        &[("root.tect", "variable Input\nfunction Producer Input\n    > Output\n")],
        "root.tect",
    );
    let mut flow = Flow::new(true);
    flow.simulate(&workspace.structure);
    workspace.structure.diagnostics.extend(flow.diagnostics.clone());
    assert_eq!(flow.status, FlowStatus::Blocked);
}

#[test]
fn unresolved_next_blocks_execution_but_keeps_the_static_graph() {
    let source = "\\
variable Input
variable Output
function main Input
    > Output next MissingFunction
";
    let (workspace, flow) = simulate("unresolved-next", source);
    assert_eq!(flow.status, FlowStatus::Blocked);
    assert!(
        errors(&workspace).iter().any(|message|
            message.contains("Undefined function: 'MissingFunction'")
        ),
        "diagnostics: {:?}",
        errors(&workspace)
    );
    let main = workspace.structure.catalog["main"].uid;
    assert!(flow.edges.iter().any(|edge| edge.from_node_uid == main));
}
