//! Graph-driven execution tests.

use super::common::{analyze_files, messages};
use crate::engine::{Flow, FlowStatus};
use crate::models::{hash_name, EdgeRelation};
use crate::engine::CollectionSource;
use std::collections::HashMap;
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
fn a_repeated_execution_state_is_reported_as_a_loop_on_a_complete_analysis() {
    let source = "\
variable Tick
function main
    > Tick next Loop
function Loop Tick
    > Tick next Loop
";
    let (workspace, flow) = simulate("cyclic-execution", source);
    assert_eq!(flow.status, FlowStatus::Complete);
    let warnings = messages(&workspace, DiagnosticSeverity::WARNING);
    assert!(warnings.iter().any(|message| message.starts_with("Loop: execution returns to 'Loop'")));
    assert!(!warnings.iter().any(|message| message.starts_with("Analysis incomplete")));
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

// A loop closes when an execution returns to a state it already visited. The
// state is explored once, so the analysis stays complete and the loop is a warning.

fn loop_reported(flow: &Flow) -> bool {
    flow.diagnostics.iter().any(|d| d.message.starts_with("Loop: execution returns to"))
}

#[test]
fn a_self_loop_through_next_is_a_warning_on_a_complete_analysis() {
    let source = "\
variable Input
variable Token
function main Input
    > Token next Spin
function Spin Token
    > Token next Spin
";
    let (_, flow) = simulate("self-loop", source);
    assert_eq!(flow.status, FlowStatus::Complete);
    assert!(loop_reported(&flow));
}

#[test]
fn a_two_function_loop_is_a_warning_on_a_complete_analysis() {
    let source = "\
variable Input
variable Token
function main Input
    > Token next Ping
function Ping Token
    > Token next Pong
function Pong Token
    > Token next Ping
";
    let (_, flow) = simulate("two-function-loop", source);
    assert_eq!(flow.status, FlowStatus::Complete);
    assert!(loop_reported(&flow));
}

#[test]
fn a_loop_that_accumulates_tokens_stops_at_the_transition_budget() {
    let source = "\
variable Input
variable Token
function main Input
    > Token next Grow
function Grow Token
    > Token, Token next Grow
";
    let workspace = analyze_files("accumulating-loop", &[("root.tect", source)], "root.tect");
    let mut flow = Flow::new(true).with_max_transitions(50);
    flow.simulate(&workspace.structure);
    assert_eq!(flow.status, FlowStatus::Incomplete);
    assert!(!loop_reported(&flow), "the pool never repeats, so only the budget can stop it");
    assert!(flow.diagnostics.iter().any(|d| d.message.contains("transition budget")));
}

#[test]
fn rejoining_failure_paths_are_not_mistaken_for_a_cycle() {
    let (_, flow) = simulate("rejoining-failures", &rejoining_failure_chain(3));
    assert_eq!(flow.status, FlowStatus::Complete);
    assert!(!loop_reported(&flow));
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

fn conflicts(workspace: &crate::analyzer::Workspace, flow: &Flow) -> Vec<String> {
    codes(workspace, flow).into_iter()
        .filter(|(code, _)| *code == crate::models::DiagnosticCode::Conflict)
        .map(|(_, message)| message)
        .collect()
}

#[test]
fn two_functions_taking_one_token_conflict_and_both_are_still_explored() {
    let (workspace, flow) = simulate("inferred-fan-out", "\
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
");
    let found = conflicts(&workspace, &flow);
    assert_eq!(found.len(), 1, "{found:?}");
    assert!(found[0].contains("'UseLeft'") && found[0].contains("'UseRight'") && found[0].contains("'Shared'"));
    assert_eq!(flow.metrics.successor_candidates_probed, 2);
    assert_eq!(flow.status, FlowStatus::Blocked);
    assert!(flow.pools.iter().any(|pool| pool.variables.iter().any(|token| token.kind.name() == "LeftResult")));
    assert!(flow.pools.iter().any(|pool| pool.variables.iter().any(|token| token.kind.name() == "RightResult")));
}

#[test]
fn a_choice_written_as_alternative_outputs_is_not_a_conflict() {
    let (workspace, flow) = simulate("choice-as-branches", "\
variable Req
variable Approved
variable Rejected
variable Done
function main
    > Req
function Decide Req
    > Approved
    | Rejected
function Accept Approved
    > Done
function Decline Rejected
    > Done
");
    assert!(conflicts(&workspace, &flow).is_empty());
}

#[test]
fn outputting_the_token_twice_serves_both_consumers() {
    let (workspace, flow) = simulate("token-twice", "\
variable Shared
variable A
variable B
function main
    > Shared, Shared
function UseA Shared
    > A
function UseB Shared
    > B
");
    assert!(conflicts(&workspace, &flow).is_empty(), "{:?}", conflicts(&workspace, &flow));
}

#[test]
fn three_consumers_of_two_tokens_conflict_although_every_pair_fits() {
    let (workspace, flow) = simulate("three-for-two", "\
variable Shared
variable A
variable B
variable C
function main
    > Shared, Shared
function UseA Shared
    > A
function UseB Shared
    > B
function UseC Shared
    > C
");
    let found = conflicts(&workspace, &flow);
    assert_eq!(found.len(), 1, "{found:?}");
    assert!(found[0].contains("'UseC'") && found[0].contains("'Shared'"), "{found:?}");
}

#[test]
fn constants_and_explicit_next_never_conflict() {
    let (workspace, flow) = simulate("conflict-exempt", "\
constant Config
variable Req
variable A
variable B
function main
    > Req, Config
function UseA Config
    > A
function UseB Config
    > B
");
    assert!(conflicts(&workspace, &flow).is_empty());

    let (workspace, flow) = simulate("conflict-next", "\
variable Req
variable A
variable B
function main
    > Req next UseA
function UseA Req
    > A
function UseB Req
    > B
");
    assert!(conflicts(&workspace, &flow).is_empty());
}

#[test]
fn two_functions_over_one_collection_conflict_but_one_function_per_member_does_not() {
    let (workspace, flow) = simulate("collection-conflict", "\
variable Item
variable A
variable B
function main
    > [Item]
function EachA Item
    > A
function EachB Item
    > B
");
    assert_eq!(conflicts(&workspace, &flow).len(), 1);

    let (workspace, flow) = simulate("collection-single", "\
variable Item
variable A
function main
    > [Item]
function EachA Item
    > A
");
    assert!(conflicts(&workspace, &flow).is_empty());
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
    let source = "\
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
    assert!(flow.nodes.iter().any(|node| node.function.name == "main"));
}

#[test]
fn complexity_metrics_separate_static_graph_and_runtime_work() {
    let source = "\
variable Input
variable Start
variable Result
function main Input
    > Start next Produce
function Produce Start
    > Result
";
    let (_, flow) = simulate("complexity-metrics", source);

    assert_eq!(flow.metrics.static_nodes, 2);
    assert!(flow.metrics.static_edges >= 1);
    assert!(flow.metrics.max_static_out_degree >= 1);
    assert_eq!(flow.metrics.input_contract_slots_indexed, 2);
    assert_eq!(flow.metrics.output_contract_slots_indexed, 2);
    assert_eq!(flow.metrics.successor_candidates_probed, 0);
    assert_eq!(flow.metrics.analysis_transitions, 2);
    assert_eq!(flow.metrics.abstract_token_occurrences_produced, 2);
    assert_eq!(flow.metrics.max_pending_executions, 1);
}

#[test]
fn known_collection_sizes_report_cartesian_expansion_estimate() {
    let source = "\
variable Paragraph
variable Annotation
variable Result
function main
    > [Paragraph], [Annotation]
function Combine Paragraph, Annotation
    > Result
";
    let cardinalities = HashMap::from([
        (
            CollectionSource {
                producer_uid: hash_name("main"),
                branch_index: 0,
                artifact_uid: hash_name("Paragraph"),
            },
            3,
        ),
        (
            CollectionSource {
                producer_uid: hash_name("main"),
                branch_index: 0,
                artifact_uid: hash_name("Annotation"),
            },
            4,
        ),
    ]);
    let workspace = analyze_files("cartesian-expansion-estimate", &[("root.tect", source)], "root.tect");
    let mut flow = Flow::new(true).with_collection_cardinalities(cardinalities);
    let graph = flow.simulate(&workspace.structure);

    assert_eq!(flow.metrics.expansion_estimates.len(), 1);
    assert_eq!(flow.metrics.expansion_estimates[0].cardinalities, vec![Some(3), Some(4)]);
    assert_eq!(flow.metrics.expansion_estimates[0].combinations, Some(12));
    assert_eq!(flow.metrics.expansion_estimates[0].resolution, crate::models::ExpansionResolution::Exact);
    assert_eq!(flow.metrics.estimated_expansion_combinations, Some(12));
    let complexity = graph.complexity.expect("graph complexity is serialized");
    assert_eq!(complexity.expansion_estimates.len(), 1);
    assert_eq!(complexity.expansion_estimates[0].combinations, Some(12));
    assert_eq!(complexity.expansion_estimates[0].source_candidate_counts, vec![1, 1]);

    let combine: Vec<_> = graph.logical_invocations.iter()
        .filter(|invocation| invocation.function_uid == hash_name("Combine"))
        .collect();
    assert_eq!(combine.len(), 12);
    assert!(combine.iter().all(|invocation|
        invocation.expansion_group.is_some() && invocation.inputs.len() == 2
    ));
    assert!(combine.iter().all(|invocation| {
        let collection_ids: Vec<_> = invocation.inputs.iter().filter_map(|input| {
            match input {
                crate::invocation::InputBinding::CollectionMember { collection, .. } =>
                    Some(*collection),
                _ => None,
            }
        }).collect();
        collection_ids.len() == 2 && collection_ids[0] != collection_ids[1]
    }));

    assert_eq!(graph.expansion_groups.len(), 1);
    assert_eq!(graph.expansion_groups[0].planned_invocations, Some(12));
    assert_eq!(
        graph.expansion_groups[0].status,
        crate::invocation::ExpansionPlanningStatus::Exact,
    );
    assert_eq!(complexity.logical_invocations_derived, 13);
    assert_eq!(complexity.expanded_invocations_derived, 12);
}

#[test]
fn unknown_collection_sizes_remain_symbolic() {
    let source = "\
variable Paragraph
variable Annotation
variable Result
function main
    > [Paragraph], [Annotation]
function Combine Paragraph, Annotation
    > Result
";
    let workspace = analyze_files("symbolic-expansion-estimate", &[("root.tect", source)], "root.tect");
    let mut flow = Flow::new(true);
    let graph = flow.simulate(&workspace.structure);

    assert_eq!(flow.metrics.expansion_estimates.len(), 1);
    assert_eq!(flow.metrics.expansion_estimates[0].cardinalities, vec![None, None]);
    assert_eq!(flow.metrics.expansion_estimates[0].combinations, None);
    assert_eq!(flow.metrics.expansion_estimates[0].resolution, crate::models::ExpansionResolution::UnknownCardinality);
    assert_eq!(flow.metrics.estimated_expansion_combinations, None);

    
    assert!(graph.logical_invocations.iter()
        .all(|invocation| invocation.function_uid != hash_name("Combine")));
    assert_eq!(graph.expansion_groups.len(), 1);
    assert_eq!(
        graph.expansion_groups[0].status,
        crate::invocation::ExpansionPlanningStatus::UnknownCardinality,
    );
}

#[test]
fn ambiguous_collection_producers_do_not_get_combined_implicitly() {
    let source = "\
variable Paragraph
variable Result
function main
    > [Paragraph] next ProduceMore
function ProduceMore
    > [Paragraph]
function Combine Paragraph
    > Result
";
    let cardinalities = HashMap::from([(
        CollectionSource {
            producer_uid: hash_name("main"),
            branch_index: 0,
            artifact_uid: hash_name("Paragraph"),
        },
        3,
    )]);
    let workspace = analyze_files("separate-collection-instances", &[("root.tect", source)], "root.tect");
    let mut flow = Flow::new(true).with_collection_cardinalities(cardinalities);
    flow.simulate(&workspace.structure);

    let estimate = flow.metrics.expansion_estimates.iter()
        .find(|estimate| estimate.consumer_uid == hash_name("Combine"))
        .expect("Combine should have an expansion estimate");
    assert_eq!(estimate.source_candidates[0].len(), 2);
    assert_eq!(estimate.cardinalities, vec![None]);
    assert_eq!(estimate.combinations, None);
    assert_eq!(estimate.resolution, crate::models::ExpansionResolution::AmbiguousSources);
}

#[test]
fn zero_cardinality_produces_zero_combinations() {
    let source = "\
variable Paragraph
variable Result
function main
    > [Paragraph]
function Combine Paragraph
    > Result
";
    let cardinalities = HashMap::from([(
        CollectionSource {
            producer_uid: hash_name("main"),
            branch_index: 0,
            artifact_uid: hash_name("Paragraph"),
        },
        0,
    )]);
    let workspace = analyze_files("empty-collection", &[("root.tect", source)], "root.tect");
    let mut flow = Flow::new(true).with_collection_cardinalities(cardinalities);
    let graph = flow.simulate(&workspace.structure);

    assert_eq!(flow.metrics.expansion_estimates[0].combinations, Some(0));
    assert_eq!(flow.metrics.expansion_estimates[0].resolution, crate::models::ExpansionResolution::Exact);
    assert_eq!(flow.metrics.estimated_expansion_combinations, Some(0));
    
    assert_eq!(graph.expansion_groups.len(), 1);
    assert_eq!(graph.expansion_groups[0].planned_invocations, Some(0));
    assert_eq!(
        graph.expansion_groups[0].status,
        crate::invocation::ExpansionPlanningStatus::Exact,
    );
    assert!(graph.logical_invocations.iter()
        .all(|invocation| invocation.function_uid != hash_name("Combine")));
}

#[test]
fn collection_valued_input_binds_the_whole_collection_without_expansion() {
    let source = "\
variable Article
variable Archive
function main
    > [Article]
function Store [Article]
    > Archive
";
    let cardinalities = HashMap::from([(
        CollectionSource {
            producer_uid: hash_name("main"),
            branch_index: 0,
            artifact_uid: hash_name("Article"),
        },
        3,
    )]);
    let workspace = analyze_files("whole-collection-input", &[("root.tect", source)], "root.tect");
    let mut flow = Flow::new(true).with_collection_cardinalities(cardinalities);
    let graph = flow.simulate(&workspace.structure);

    let store: Vec<_> = graph.logical_invocations.iter()
        .filter(|invocation| invocation.function_uid == hash_name("Store"))
        .collect();
    assert_eq!(store.len(), 1);
    assert_eq!(store[0].expansion_group, None);
    assert!(store[0].inputs.iter().any(|input|
        matches!(input, crate::invocation::InputBinding::Collection { input_index: 0, .. })
    ));
    assert!(graph.expansion_groups.is_empty());
}

#[test]
fn invocation_enumeration_budget_marks_analysis_incomplete() {
    let source = "\
variable Article
variable Annotation
variable Result
function main
    > [Article], [Annotation]
function Combine Article, Annotation
    > Result
";
    let cardinalities = HashMap::from([
        (CollectionSource {
            producer_uid: hash_name("main"),
            branch_index: 0,
            artifact_uid: hash_name("Article"),
        }, 3),
        (CollectionSource {
            producer_uid: hash_name("main"),
            branch_index: 0,
            artifact_uid: hash_name("Annotation"),
        }, 4),
    ]);
    let workspace = analyze_files("bounded-invocation-expansion", &[("root.tect", source)], "root.tect");
    let mut flow = Flow::new(true)
        .with_collection_cardinalities(cardinalities)
        .with_max_expanded_invocations(3);
    let graph = flow.simulate(&workspace.structure);

    assert_eq!(flow.status, FlowStatus::Incomplete);
    assert_eq!(graph.expansion_groups.len(), 1);
    assert_eq!(graph.expansion_groups[0].planned_invocations, Some(12));
    assert_eq!(
        graph.expansion_groups[0].status,
        crate::invocation::ExpansionPlanningStatus::BudgetExceeded,
    );
    assert!(graph.logical_invocations.iter()
        .all(|invocation| invocation.function_uid != hash_name("Combine")));
}

#[test]
fn nested_expansion_uses_the_collection_created_by_the_prior_expansion() {
    let source = "\
variable Article
variable HTML
variable Summary
function main
    > [Article]
function Render Article
    > HTML
function Summarize HTML
    > Summary
";
    let cardinalities = HashMap::from([(
        CollectionSource {
            producer_uid: hash_name("main"),
            branch_index: 0,
            artifact_uid: hash_name("Article"),
        },
        3,
    )]);
    let workspace = analyze_files("nested-logical-expansion", &[("root.tect", source)], "root.tect");
    let mut flow = Flow::new(true).with_collection_cardinalities(cardinalities);
    let graph = flow.simulate(&workspace.structure);

    let render: Vec<_> = graph.logical_invocations.iter()
        .filter(|invocation| invocation.function_uid == hash_name("Render"))
        .collect();
    let summarize: Vec<_> = graph.logical_invocations.iter()
        .filter(|invocation| invocation.function_uid == hash_name("Summarize"))
        .collect();
    assert_eq!(render.len(), 3);
    assert_eq!(summarize.len(), 3);
    assert_eq!(graph.expansion_groups.len(), 2);
    assert!(graph.expansion_groups.iter().all(|group|
        group.status == crate::invocation::ExpansionPlanningStatus::Exact
            && group.planned_invocations == Some(3)
    ));
}

#[test]
fn graph_json_exposes_complexity_report() {
    let source = "\
variable Input
variable Output
function main Input
    > Output
";
    let workspace = analyze_files("graph-complexity-json", &[("root.tect", source)], "root.tect");
    let mut flow = Flow::new(true);
    let graph = flow.simulate(&workspace.structure);
    let complexity = graph.complexity.as_ref().expect("analyzed graphs expose complexity");

    assert_eq!(complexity.static_function_nodes, 1);
    assert_eq!(complexity.analysis_transitions, 1);
    assert_eq!(complexity.abstract_token_occurrences_produced, 1);
    let json = serde_json::to_value(&graph).expect("graph serializes");
    assert!(json.get("complexity").is_some());
}

#[test]
fn repeated_collection_artifact_inputs_are_not_misreported_as_n_squared() {
    let source = "\
variable Item
variable Result
function main
    > [Item]
function Pair Item, Item
    > Result
";
    let cardinalities = HashMap::from([(
        CollectionSource {
            producer_uid: hash_name("main"),
            branch_index: 0,
            artifact_uid: hash_name("Item"),
        },
        3,
    )]);
    let workspace = analyze_files("repeated-collection-input", &[("root.tect", source)], "root.tect");
    let mut flow = Flow::new(true).with_collection_cardinalities(cardinalities);
    flow.simulate(&workspace.structure);

    let estimate = flow.metrics.expansion_estimates.iter()
        .find(|estimate| estimate.consumer_uid == hash_name("Pair"))
        .expect("Pair should have an expansion estimate");
    assert_eq!(estimate.cardinalities, vec![Some(3), Some(3)]);
    assert!(estimate.has_repeated_artifact_dimensions);
    assert_eq!(estimate.combinations, None);
    assert_eq!(estimate.resolution, crate::models::ExpansionResolution::RepeatedInput);
}


#[test]
fn cardinality_product_overflow_is_reported_explicitly() {
    let source = "\
variable Left
variable Right
variable Result
function main
    > [Left], [Right]
function Combine Left, Right
    > Result
";
    let cardinalities = HashMap::from([
        (
            CollectionSource {
                producer_uid: hash_name("main"),
                branch_index: 0,
                artifact_uid: hash_name("Left"),
            },
            usize::MAX,
        ),
        (
            CollectionSource {
                producer_uid: hash_name("main"),
                branch_index: 0,
                artifact_uid: hash_name("Right"),
            },
            2,
        ),
    ]);
    let workspace = analyze_files("cardinality-overflow", &[("root.tect", source)], "root.tect");
    let mut flow = Flow::new(true).with_collection_cardinalities(cardinalities);
    flow.simulate(&workspace.structure);

    let estimate = flow.metrics.expansion_estimates.iter()
        .find(|estimate| estimate.consumer_uid == hash_name("Combine"))
        .expect("Combine should have an expansion estimate");
    assert_eq!(estimate.combinations, None);
    assert_eq!(estimate.resolution, crate::models::ExpansionResolution::Overflow);
    assert_eq!(flow.metrics.estimated_expansion_combinations, None);
}

#[test]
#[ignore = "manual graph scaling benchmark; run with --ignored --nocapture"]
fn benchmark_static_graph_scaling() {
    use std::fmt::Write as _;
    use std::time::Instant;

    for function_count in [100usize, 200, 400] {
        let mut source = String::from("variable Input\n");
        for index in 0..=function_count {
            writeln!(&mut source, "variable T{index}").unwrap();
        }
        source.push_str("function main Input\n    > T0 next F0\n");
        for index in 0..function_count {
            if index + 1 < function_count {
                writeln!(
                    &mut source,
                    "function F{index} T{index}\n    > T{} next F{}",
                    index + 1,
                    index + 1,
                ).unwrap();
            } else {
                writeln!(
                    &mut source,
                    "function F{index} T{index}\n    > T{}",
                    index + 1,
                ).unwrap();
            }
        }

        let started = Instant::now();
        let workspace = analyze_files(
            "static-graph-scaling-benchmark",
            &[("root.tect", &source)],
            "root.tect",
        );
        let mut flow = Flow::new(true);
        let graph = flow.simulate(&workspace.structure);
        let elapsed = started.elapsed();

        assert_eq!(flow.metrics.static_nodes, function_count + 1);
        println!(
            "functions={}, edges={}, transitions={}, elapsed={:?}",
            function_count + 1,
            graph.complexity.as_ref().unwrap().static_dependency_edges,
            flow.metrics.analysis_transitions,
            elapsed,
        );
    }
}

/// Chain of `steps` fallible steps. Each failure is rescued by a handler that
/// produces the same artifact as the success branch, so every path re-joins
/// with an equivalent pool and the number of paths doubles per step.
fn rejoining_failure_chain(steps: usize) -> String {
    use std::fmt::Write as _;

    let mut source = String::from("variable Input\n");
    for index in 0..=steps {
        writeln!(&mut source, "variable T{index}").unwrap();
    }
    for index in 0..steps {
        writeln!(&mut source, "error E{index}").unwrap();
    }
    source.push_str("function main Input\n    > T0\n");
    for index in 0..steps {
        writeln!(
            &mut source,
            "function S{index} T{index}\n    > T{next}\n    | E{index}\nfunction H{index} E{index}\n    > T{next}",
            next = index + 1,
        ).unwrap();
    }
    source
}

#[test]
#[ignore = "manual path-explosion benchmark; run with --ignored --nocapture"]
fn benchmark_rejoining_failure_chain_scaling() {
    use crate::state::MergePolicy;
    use std::time::Instant;

    for policy in [MergePolicy::None, MergePolicy::Exact] {
        for steps in [4usize, 8, 12, 14, 30, 100] {
            let source = rejoining_failure_chain(steps);
            let workspace = analyze_files(
                "rejoining-failure-chain-benchmark",
                &[("root.tect", &source)],
                "root.tect",
            );
            let started = Instant::now();
            let mut flow = Flow::new(true).with_merge_policy(policy);
            let graph = flow.simulate(&workspace.structure);
            println!(
                "{policy:?} steps={steps}, transitions={}, merged={}, edges={}, invocations={}, status={:?}, elapsed={:?}",
                flow.metrics.analysis_transitions,
                flow.metrics.paths_merged,
                graph.edges.len(),
                graph.logical_invocations.len(),
                flow.status,
                started.elapsed(),
            );
        }
    }
}

/// Everything observable about a run except per-path counters and token ids.
struct ObservedRun {
    status: FlowStatus,
    diagnostics: Vec<String>,
    /// (from node, to node, token kind, relation)
    edges: std::collections::HashSet<(u32, u32, u32, EdgeRelation)>,
    flow: Flow,
}

fn observable_run(source: &str, policy: crate::state::MergePolicy) -> ObservedRun {
    // Tests run in parallel and `analyze_files` keys its directory by label.
    static RUNS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let label = format!("merge-policy-{}", RUNS.fetch_add(1, std::sync::atomic::Ordering::Relaxed));
    let workspace = analyze_files(&label, &[("root.tect", source)], "root.tect");
    let mut flow = Flow::new(true).with_merge_policy(policy);
    let graph = flow.simulate(&workspace.structure);
    let mut diagnostics: Vec<String> = flow.diagnostics.iter().map(|d| d.message.clone()).collect();
    diagnostics.sort();
    let edges = graph.edges.iter()
        .map(|edge| (edge.from_node_uid, edge.to_node_uid, edge.token.kind.uid(), edge.relation.clone()))
        .collect();
    ObservedRun { status: flow.status, diagnostics, edges, flow }
}

#[test]
fn merging_equivalent_states_does_not_change_what_is_reported() {
    use crate::state::MergePolicy;

    let mut sources: Vec<String> = (1..=6).map(rejoining_failure_chain).collect();
    sources.push("\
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
".to_string());
    sources.push("\
variable Input
variable Token
function main Input
    > Token next Spin
function Spin Token
    > Token next Spin
".to_string());
    sources.push("\
variable Input
variable Missing
variable Done
function main Input
    > Input next Needs
function Needs Missing
    > Done
".to_string());

    for source in &sources {
        let per_path = observable_run(source, MergePolicy::None);
        let merged = observable_run(source, MergePolicy::Exact);
        assert_eq!(per_path.status, merged.status, "status differs for:\n{source}");
        assert_eq!(per_path.diagnostics, merged.diagnostics, "diagnostics differ for:\n{source}");
        assert_eq!(per_path.edges, merged.edges, "edges differ for:\n{source}");
    }
}

#[test]
fn merging_makes_a_rejoining_failure_chain_linear() {
    let source = rejoining_failure_chain(30);
    let run = observable_run(&source, crate::state::MergePolicy::Exact);
    assert_eq!(run.status, FlowStatus::Complete);
    assert!(run.flow.metrics.paths_merged > 0);
    assert!(
        run.flow.metrics.analysis_transitions < 500,
        "{}", run.flow.metrics.analysis_transitions,
    );
}

fn cost_of(label: &str, source: &str) -> crate::models::GraphCost {
    let workspace = analyze_files(label, &[("root.tect", source)], "root.tect");
    let mut flow = Flow::new(true);
    flow.simulate(&workspace.structure)
        .cost
        .expect("an analyzed entry point has a cost report")
}

#[test]
fn applications_grow_with_the_product_of_the_sizes_a_function_expands_over() {
    let cost = cost_of("cost-product", "\
variable Paragraph
variable Annotation
variable Report
function main
    > [Paragraph], [Annotation]
function Combine Paragraph, Annotation
    > Report
");
    assert_eq!(cost.program.applications, "O(n_Annotation*n_Paragraph)");
    let names: Vec<_> = cost.size_variables.iter().map(|variable| variable.name.as_str()).collect();
    assert_eq!(names, ["n_Annotation", "n_Paragraph"]);
    assert!(cost.unresolved_functions.is_empty());
}

#[test]
fn each_output_branch_is_costed_separately_and_the_program_takes_the_worst() {
    let cost = cost_of("cost-branches", "\
variable Item
variable Flag
variable Done
function main
    > [Item]
    | Flag
function Each Item
    > Done
function Single Flag
    > Done
");
    let branch = |index: usize| cost.branches.iter()
        .find(|branch| branch.function_name == "main" && branch.branch_index == index)
        .map(|branch| branch.bound.applications.clone())
        .expect("branch must be costed");
    let order: Vec<_> = cost.branches.iter()
        .map(|branch| (branch.function_name.as_str(), branch.branch_index))
        .collect();
    assert_eq!(order, [("Each", 0), ("Single", 0), ("main", 0), ("main", 1)]);
    assert_eq!(branch(0), "O(n_Item)");
    assert_eq!(branch(1), "O(1)");
    assert_eq!(cost.program.applications, "O(n_Item)");
}

#[test]
fn a_loop_is_reported_as_unbounded_and_names_its_functions() {
    let cost = cost_of("cost-loop", "\
variable Input
variable Token
function main Input
    > Token next Spin
function Spin Token
    > Token next Spin
");
    assert_eq!(cost.program.applications, "unbounded");
    assert_eq!(cost.program.loop_functions, ["Spin"]);
}

#[test]
fn collection_sources_sharing_an_artifact_name_are_told_apart_by_producer() {
    let cost = cost_of("cost-names", "\
variable Item
variable Done
function main
    > [Item], Done
function Other Done
    > [Item]
");
    let names: Vec<_> = cost.size_variables.iter().map(|variable| variable.name.as_str()).collect();
    assert_eq!(names, ["n_Other_Item", "n_main_Item"]);
}

#[test]
fn a_collection_made_by_an_expansion_multiplies_the_next_expansion() {
    let cost = cost_of("cost-nested", "\
variable Item
variable Extra
variable Result
variable Done
function main
    > [Item], [Extra]
function Each Item
    > Result
function Use Result, Extra
    > Done
");
    assert_eq!(cost.program.applications, "O(n_Extra*n_Item)");
    assert!(cost.unresolved_functions.is_empty());
}

fn diagnostic_with_code(
    workspace: &crate::analyzer::Workspace,
    flow: &Flow,
    code: crate::models::DiagnosticCode,
) -> crate::models::DiagnosticWithContext {
    workspace.structure.diagnostics.iter()
        .chain(&flow.diagnostics)
        .find(|diagnostic| diagnostic.code == Some(code))
        .cloned()
        .unwrap_or_else(|| panic!("no {code:?} diagnostic"))
}

#[test]
fn a_blocked_function_says_what_to_add_when_nothing_produces_its_input() {
    let (workspace, flow) = simulate("help-blocked", "\
variable Input
variable Settings
variable Done
function main Input
    > Input next Needs
function Needs Settings
    > Done
");
    let diagnostic = diagnostic_with_code(&workspace, &flow, crate::models::DiagnosticCode::Blocked);
    let help = diagnostic.help.expect("blocked functions come with advice");
    assert!(help.contains("Nothing outputs 'Settings'"), "{help}");
    assert!(help.contains("outputs of 'main'"), "{help}");
}

#[test]
fn a_blocked_function_points_at_the_branch_when_the_input_is_produced_elsewhere() {
    let (workspace, flow) = simulate("help-blocked-elsewhere", "\
variable Input
variable Settings
variable Done
function main Input
    > Input next Needs
function Needs Settings
    > Done
function Configure Done
    > Settings
");
    let diagnostic = diagnostic_with_code(&workspace, &flow, crate::models::DiagnosticCode::Blocked);
    let help = diagnostic.help.expect("blocked functions come with advice");
    assert!(help.contains("produced elsewhere"), "{help}");
}

#[test]
fn an_unhandled_error_and_an_unused_symbol_come_with_advice() {
    let (workspace, flow) = simulate("help-unhandled", "\
error Oops
variable Spare
function main
    > Oops
");
    let unhandled = diagnostic_with_code(&workspace, &flow, crate::models::DiagnosticCode::UnhandledError);
    assert!(unhandled.help.unwrap().contains("takes 'Oops' as an input"));
    let unused = workspace.structure.diagnostics.iter()
        .find(|diagnostic| diagnostic.message.contains("'Spare'"))
        .expect("an unused symbol is reported");
    assert_eq!(unused.code, Some(crate::models::DiagnosticCode::UnusedSymbol));
    assert!(unused.help.as_deref().unwrap().contains("remove it"));
}

#[test]
fn a_loop_comes_with_advice_and_a_code() {
    let (workspace, flow) = simulate("help-loop", "\
variable Token
function main
    > Token next Spin
function Spin Token
    > Token next Spin
");
    let diagnostic = diagnostic_with_code(&workspace, &flow, crate::models::DiagnosticCode::Loop);
    assert!(diagnostic.help.unwrap().contains("intended"));
}

#[test]
fn use_cases_list_each_way_the_program_ends_with_failures_marked() {
    let workspace = analyze_files("use-cases", &[("root.tect", "\
variable Input
variable Parsed
variable Report
error BadInput
function main Input
    > Input
function Parse Input
    > Parsed
    | BadInput
function Publish Parsed
    > Report
")], "root.tect");
    let mut flow = Flow::new(true);
    let graph = flow.simulate(&workspace.structure);
    let summary: Vec<_> = graph.use_cases.iter()
        .map(|case| (case.steps.join(">"), case.outputs.join(","), case.is_failure))
        .collect();
    assert_eq!(summary, [
        ("main>Parse".to_string(), "BadInput".to_string(), true),
        ("main>Parse>Publish".to_string(), "Report".to_string(), false),
    ]);
    let text = crate::models::GraphUseCase::render_list(&graph.use_cases);
    assert!(text.starts_with("1. Publish — ends with Report"), "{text}");
}

fn apply_fix(source: &str, fix: &crate::models::QuickFix) -> String {
    let mut fixed = source.to_string();
    fixed.replace_range(fix.range.start..fix.range.end, &fix.text);
    fixed
}

fn first_fix(
    workspace: &crate::analyzer::Workspace,
    flow: &Flow,
    code: crate::models::DiagnosticCode,
) -> crate::models::QuickFix {
    diagnostic_with_code(workspace, flow, code)
        .fixes
        .into_iter()
        .next()
        .expect("the diagnostic offers a fix")
}

#[test]
fn listing_an_unproduced_input_among_main_outputs_clears_the_blocked_function() {
    let source = "\
variable Input
variable Settings
variable Done
function main Input
    > Input next Needs
function Needs Settings
    > Done
";
    let (workspace, flow) = simulate("fix-blocked", source);
    let fix = first_fix(&workspace, &flow, crate::models::DiagnosticCode::Blocked);
    assert_eq!(fix.title, "Add 'Settings' to the data 'main' starts with");

    let fixed = apply_fix(source, &fix);
    assert!(fixed.contains("> Input, Settings next Needs"), "{fixed}");
    let (workspace, flow) = simulate("fix-blocked-applied", &fixed);
    let blocked = workspace.structure.diagnostics.iter().chain(&flow.diagnostics)
        .any(|diagnostic| diagnostic.code == Some(crate::models::DiagnosticCode::Blocked));
    assert!(!blocked, "{:?}", flow.diagnostics);
}

#[test]
fn a_handler_stub_clears_the_unhandled_error() {
    let source = "\
error Oops
function main
    > Oops
";
    let (workspace, flow) = simulate("fix-handler", source);
    let fix = first_fix(&workspace, &flow, crate::models::DiagnosticCode::UnhandledError);
    let fixed = apply_fix(source, &fix);
    assert!(fixed.contains("\nfunction HandleOops Oops"), "{fixed}");
    let (workspace, flow) = simulate("fix-handler-applied", &format!("{fixed}\n"));
    let unhandled = workspace.structure.diagnostics.iter().chain(&flow.diagnostics)
        .any(|diagnostic| diagnostic.code == Some(crate::models::DiagnosticCode::UnhandledError));
    assert!(!unhandled, "{:?}", flow.diagnostics);
}

fn codes(workspace: &crate::analyzer::Workspace, flow: &Flow) -> Vec<(crate::models::DiagnosticCode, String)> {
    let mut found: Vec<_> = workspace.structure.diagnostics.iter().chain(&flow.diagnostics)
        .filter_map(|diagnostic| diagnostic.code.map(|code| (code, diagnostic.message.clone())))
        .collect();
    found.sort_by(|left, right| left.1.cmp(&right.1));
    found.dedup();
    found
}

#[test]
fn a_function_that_runs_is_not_reported_as_unused_or_unreachable() {
    let (workspace, flow) = simulate("no-false-unused", "\
variable Input
variable Output
function main
    > Input
function Work Input
    > Output
function Finish Output
    > Output
");
    let kinds: Vec<_> = codes(&workspace, &flow).into_iter().map(|(code, _)| code).collect();
    assert!(!kinds.contains(&crate::models::DiagnosticCode::UnusedSymbol), "{kinds:?}");
    assert!(!kinds.contains(&crate::models::DiagnosticCode::Unreachable), "{kinds:?}");
}

#[test]
fn a_function_whose_inputs_are_never_produced_is_reported_unreachable() {
    let (workspace, flow) = simulate("unreachable", "\
variable Input
variable Other
variable Output
function main
    > Input
function Work Input
    > Output
function Orphan Other
    > Output
");
    let found = codes(&workspace, &flow);
    assert!(found.iter().any(|(code, message)|
        *code == crate::models::DiagnosticCode::Unreachable && message.contains("'Orphan'")), "{found:?}");
    assert!(!found.iter().any(|(code, message)|
        *code == crate::models::DiagnosticCode::Unreachable && message.contains("'Work'")), "{found:?}");
}

#[test]
fn an_imported_definition_that_the_root_does_not_use_is_not_reported() {
    let workspace = analyze_files("unused-in-import", &[
        ("shared.tect", "variable Shared\nvariable Spare\n"),
        ("root.tect", "import \"shared.tect\"\nvariable Own\nvariable Idle\nfunction main\n    > Shared, Own\n"),
    ], "root.tect");
    let unused: Vec<_> = workspace.structure.diagnostics.iter()
        .filter(|diagnostic| diagnostic.code == Some(crate::models::DiagnosticCode::UnusedSymbol))
        .map(|diagnostic| diagnostic.message.clone())
        .collect();
    assert_eq!(unused, ["Unused symbol: 'Idle'"]);
}

const ARCHIVE_AFTER_DENIAL: &str = "\
variable Req
variable User
variable Trace
variable Done
error Denied
function main
    > Req
function Auth Req
    > User
    | Denied, Trace
function Archive Trace
    > Done
function Refuse Denied
";

#[test]
fn a_function_that_runs_while_an_error_is_unhandled_and_does_not_take_it_is_flagged() {
    let (workspace, flow) = simulate("after-failure", ARCHIVE_AFTER_DENIAL);
    let found: Vec<_> = codes(&workspace, &flow).into_iter()
        .filter(|(code, _)| *code == crate::models::DiagnosticCode::RunsAfterFailure)
        .map(|(_, message)| message)
        .collect();
    assert_eq!(found.len(), 1, "{found:?}");
    assert!(found[0].contains("'Archive'") && found[0].contains("'Denied'"), "{found:?}");
}

#[test]
fn a_function_without_outputs_counts_as_run_and_as_a_way_to_end() {
    let workspace = analyze_files("no-outputs", &[("root.tect", "\
variable Req
error Denied
variable User
function main
    > Req
function Auth Req
    > User
    | Denied
function Refuse Denied
")], "root.tect");
    let mut flow = Flow::new(true);
    let graph = flow.simulate(&workspace.structure);
    assert!(!flow.diagnostics.iter().any(|d| d.code == Some(crate::models::DiagnosticCode::Unreachable)));
    assert!(graph.use_cases.iter().any(|case| case.steps.last().map(String::as_str) == Some("Refuse")
        && case.final_branch_index.is_none()));
}

#[test]
fn handling_the_failure_or_running_only_on_success_is_not_flagged() {
    let (workspace, flow) = simulate("after-failure-clean", "\
variable Req
variable User
variable Reply
error Denied
function main
    > Req
function Auth Req
    > User
    | Denied
function Serve User
    > Reply
function Refuse Denied
");
    assert!(!codes(&workspace, &flow).iter()
        .any(|(code, _)| *code == crate::models::DiagnosticCode::RunsAfterFailure));
}

fn paragraphs_and_annotations(inputs: &str) -> String {
    format!("\
variable Paragraph
variable Annotation
variable Result
function main
    > [Paragraph], [Annotation]
function Combine {inputs}
    > Result
")
}

fn sizes(paragraphs: usize, annotations: usize) -> HashMap<CollectionSource, usize> {
    let source = |artifact: &str| CollectionSource {
        producer_uid: hash_name("main"),
        branch_index: 0,
        artifact_uid: hash_name(artifact),
    };
    HashMap::from([(source("Paragraph"), paragraphs), (source("Annotation"), annotations)])
}

#[test]
fn zip_applies_a_function_once_per_pair_and_costs_one_size() {
    let source = paragraphs_and_annotations("Paragraph ~ Annotation");
    let workspace = analyze_files("zip-count", &[("root.tect", &source)], "root.tect");
    let mut flow = Flow::new(true).with_collection_cardinalities(sizes(3, 3));
    let graph = flow.simulate(&workspace.structure);

    let combine = graph.logical_invocations.iter()
        .filter(|invocation| invocation.function_uid == hash_name("Combine"))
        .count();
    assert_eq!(combine, 3);
    assert_eq!(flow.metrics.expansion_estimates[0].combinations, Some(3));
    assert!(!codes(&workspace, &flow).iter()
        .any(|(code, _)| *code == crate::models::DiagnosticCode::ImplicitProduct));

    let cost = cost_of("zip-cost", &source);
    assert_eq!(cost.program.applications, "O(n_Paragraph)");
}

#[test]
fn product_applies_a_function_to_every_pair_and_costs_the_product() {
    let source = paragraphs_and_annotations("Paragraph * Annotation");
    let workspace = analyze_files("product-count", &[("root.tect", &source)], "root.tect");
    let mut flow = Flow::new(true).with_collection_cardinalities(sizes(3, 4));
    let graph = flow.simulate(&workspace.structure);
    let combine = graph.logical_invocations.iter()
        .filter(|invocation| invocation.function_uid == hash_name("Combine"))
        .count();
    assert_eq!(combine, 12);
    assert_eq!(cost_of("product-cost", &source).program.applications, "O(n_Annotation*n_Paragraph)");
}

#[test]
fn zip_over_collections_of_different_known_sizes_is_an_error() {
    let source = paragraphs_and_annotations("Paragraph ~ Annotation");
    let workspace = analyze_files("zip-mismatch", &[("root.tect", &source)], "root.tect");
    let mut flow = Flow::new(true).with_collection_cardinalities(sizes(3, 4));
    flow.simulate(&workspace.structure);
    assert_eq!(
        flow.metrics.expansion_estimates[0].resolution,
        crate::models::ExpansionResolution::SizeMismatch
    );
    assert!(flow.diagnostics.iter().any(|diagnostic|
        diagnostic.code == Some(crate::models::DiagnosticCode::ZipSizeMismatch)
            && diagnostic.severity == DiagnosticSeverity::ERROR));
}

#[test]
fn separate_inputs_over_two_collections_warn_and_offer_both_operators() {
    let source = paragraphs_and_annotations("Paragraph, Annotation");
    let (workspace, flow) = simulate("implicit-product", &source);
    let fixes = diagnostic_with_code(&workspace, &flow, crate::models::DiagnosticCode::ImplicitProduct).fixes;
    assert_eq!(fixes.len(), 2);
    let product = apply_fix(&source, &fixes[0]);
    let zip = apply_fix(&source, &fixes[1]);
    assert!(product.contains("function Combine Paragraph * Annotation\n"), "{product}");
    assert!(zip.contains("function Combine Paragraph ~ Annotation\n"), "{zip}");
    let (workspace, flow) = simulate("implicit-product-fixed", &product);
    assert!(!codes(&workspace, &flow).iter()
        .any(|(code, _)| *code == crate::models::DiagnosticCode::ImplicitProduct));
}

#[test]
fn a_group_of_three_collections_mixes_pairing_and_product() {
    let source = "\
variable A
variable B
variable C
variable Done
function main
    > [A], [B], [C]
function Join (A ~ B) * C
    > Done
";
    let workspace = analyze_files("grouped-expansion", &[("root.tect", source)], "root.tect");
    let source_of = |name: &str| CollectionSource {
        producer_uid: hash_name("main"),
        branch_index: 0,
        artifact_uid: hash_name(name),
    };
    let sizes = HashMap::from([(source_of("A"), 3), (source_of("B"), 3), (source_of("C"), 4)]);
    let mut flow = Flow::new(true).with_collection_cardinalities(sizes);
    let graph = flow.simulate(&workspace.structure);
    let join = graph.logical_invocations.iter()
        .filter(|invocation| invocation.function_uid == hash_name("Join"))
        .count();
    assert_eq!(join, 12);
    assert!(!codes(&workspace, &flow).iter()
        .any(|(code, _)| *code == crate::models::DiagnosticCode::ImplicitProduct));
    assert_eq!(cost_of("grouped-cost", source).program.applications, "O(n_A*n_C)");

    let mismatched = HashMap::from([(source_of("A"), 3), (source_of("B"), 4), (source_of("C"), 4)]);
    let mut flow = Flow::new(true).with_collection_cardinalities(mismatched);
    flow.simulate(&workspace.structure);
    assert!(flow.diagnostics.iter().any(|d| d.code == Some(crate::models::DiagnosticCode::ZipSizeMismatch)));
}

#[test]
fn one_collection_needs_no_mode() {
    let (workspace, flow) = simulate("single-collection-mode", "\
variable Item
variable Done
function main
    > [Item]
function Each Item
    > Done
");
    assert!(!codes(&workspace, &flow).iter()
        .any(|(code, _)| *code == crate::models::DiagnosticCode::ImplicitProduct));
}

