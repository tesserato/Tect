use crate::engine::{Consumed, Flow, FlowStatus, TokenPool};
use crate::models::{Cardinality, EdgeRelation, Kind, Node, Token, Variable};
use crate::vis_js;
use tower_lsp::lsp_types::DiagnosticSeverity;
use std::fs;
use std::path::PathBuf;
use std::sync::Arc;
use tower_lsp::lsp_types::Url;

#[test]
fn generate_blog_architecture_json() -> std::io::Result<()> {
    let input_path = "../examples/dsbg.tect";
    let content = fs::read_to_string(input_path).expect("Failed to read dsbg.tect");
    let path = fs::canonicalize(PathBuf::from(input_path))?;
    let uri = Url::from_file_path(path).unwrap();

    let mut workspace = crate::analyzer::Workspace::new();
    workspace.analyze(uri, Some(content));
    assert_eq!(workspace.structure.entrypoint.as_deref(), Some("main"));
    assert!(!workspace.structure.diagnostics.iter().any(|d| d.severity == DiagnosticSeverity::ERROR));

    let mut flow = Flow::new(true);
    let graph = flow.simulate(&workspace.structure);
    assert!(graph.nodes.iter().any(|node| node.function.name == "main"));
    assert!(graph.edges.iter().any(|edge| edge.relation == EdgeRelation::DataFlow));
    assert_eq!(flow.status, FlowStatus::Complete);
    assert!(!flow.diagnostics.iter().any(|d| d.severity == DiagnosticSeverity::ERROR));

    let output_dir = "../examples/test_outputs";
    fs::create_dir_all(output_dir)?;
    fs::write(format!("{}/architecture.json", output_dir), serde_json::to_string_pretty(&graph).unwrap())?;
    fs::write(format!("{}/functions.json", output_dir), serde_json::to_string_pretty(&workspace.structure.catalog.values().collect::<Vec<_>>()).unwrap())?;
    fs::write(format!("{}/architecture.html", output_dir), vis_js::generate_interactive_html(&graph))?;

    Ok(())
}


#[test]
fn repeated_input_requirements_need_distinct_token_occurrences() {
    let kind = Kind::Variable(Arc::new(Variable::new("Value".to_string(), None)));
    let available = Token::new(kind.clone(), Cardinality::Unitary, 10);
    let first_requirement = Token::new(kind.clone(), Cardinality::Unitary, 11);
    let second_requirement = Token::new(kind, Cardinality::Unitary, 12);
    let initial_node = Arc::new(Node::new_artificial(
        "InitialNodeForRepeatedInputTest".to_string(),
        true,
        false,
        false,
    ));
    let destination = Arc::new(Node::new_artificial(
        "DestinationForRepeatedInputTest".to_string(),
        false,
        false,
        false,
    ));
    let mut pool = TokenPool::new(vec![available.clone()], initial_node);

    match pool.try_to_consume(
        vec![first_requirement, second_requirement.clone()],
        destination,
    ) {
        Consumed::SomeTokens(missing) => assert_eq!(missing, vec![second_requirement]),
        Consumed::AllTokens(_) => {
            panic!("one token occurrence must not satisfy two input requirements")
        }
    }

    // A failed attempt is atomic: the available occurrence remains in the pool.
    assert_eq!(pool.variables, vec![available]);
}

#[test]
fn each_production_gets_a_fresh_token_occurrence_id() {
    let kind = Kind::Variable(Arc::new(Variable::new("Value".to_string(), None)));
    let token = Token::new(kind, Cardinality::Unitary, 7);
    let producer = Arc::new(Node::new_artificial("FreshTokenProducer".to_string(), false, false, false));
    let mut pool = TokenPool::new(Vec::new(), producer.clone());
    pool.produce(vec![token.clone()], producer.clone());
    let first = pool.variables[0].uid;
    pool.produce(vec![token], producer);
    let second = pool.variables[1].uid;
    assert_ne!(first, second);
}


#[test]
fn imported_architecture_examples_resolve_and_execute_from_main() {
    for input_path in ["../examples/eshop/shop.tect", "../examples/tect/main.tect"] {
        let content = fs::read_to_string(input_path)
            .unwrap_or_else(|error| panic!("failed to read {input_path}: {error}"));
        let path = fs::canonicalize(PathBuf::from(input_path))
            .unwrap_or_else(|error| panic!("failed to canonicalize {input_path}: {error}"));
        let uri = Url::from_file_path(path).unwrap();

        let mut workspace = crate::analyzer::Workspace::new();
        workspace.analyze(uri, Some(content));
        assert_eq!(
            workspace.structure.entrypoint.as_deref(),
            Some("main"),
            "wrong entrypoint for {input_path}"
        );
        let parse_errors: Vec<_> = workspace.structure.diagnostics.iter()
            .filter(|diagnostic| diagnostic.severity == DiagnosticSeverity::ERROR)
            .map(|diagnostic| diagnostic.message.clone())
            .collect();
        assert!(parse_errors.is_empty(), "{input_path}: {parse_errors:?}");

        if input_path.ends_with("main.tect") {
            let main = workspace.structure.catalog.get("main").expect("root main");
            eprintln!("main IR: {main:#?}");
            for name in ["InitSourceManager", "Activate", "HandleDidChange", "GetId"] {
                let function = workspace.structure.catalog.get(name).expect(name);
                eprintln!("{name} IR: {function:#?}");
            }
        }
        let mut flow = Flow::new(true);
        flow.simulate(&workspace.structure);
        if input_path.ends_with("main.tect") {
            for (index, pool) in flow.pools.iter().enumerate() {
                eprintln!(
                    "FINAL POOL {index}: variables={:?}, errors={:?}, constants={:?}",
                    pool.variables.iter().map(|token| token.kind.name()).collect::<Vec<_>>(),
                    pool.errors.iter().map(|token| token.kind.name()).collect::<Vec<_>>(),
                    pool.constants.iter().map(|token| token.kind.name()).collect::<Vec<_>>()
                );
            }
        }
        let execution_errors: Vec<_> = flow.diagnostics.iter()
            .filter(|diagnostic| diagnostic.severity == DiagnosticSeverity::ERROR)
            .map(|diagnostic| diagnostic.message.clone())
            .collect();
        assert!(execution_errors.is_empty(), "{input_path}: {execution_errors:?}");
        assert_eq!(flow.status, FlowStatus::Complete, "{input_path}");
    }
}

