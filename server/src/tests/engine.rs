use crate::engine::{Consumed, Flow, TokenPool};
use crate::models::{Cardinality, EdgeRelation, Kind, Node, Token, Variable};
use crate::vis_js;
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

    let mut flow = Flow::new(true);
    let graph = flow.simulate(&workspace.structure);
    assert!(graph.nodes.iter().any(|node| node.function.name == "main"));
    assert!(graph.edges.iter().any(|edge| edge.relation == EdgeRelation::DataFlow));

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

