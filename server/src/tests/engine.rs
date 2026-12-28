use super::common::assert_output;
use crate::engine::{Consumed, Flow, TokenPool};
use crate::models::{Cardinality, Kind, Node, Token, Variable};
use crate::vis_js;
use std::fs;
use std::path::PathBuf;
use std::sync::Arc;
use tower_lsp::lsp_types::Url;

#[test]
fn generate_blog_architecture_json() -> std::io::Result<()> {
    // 1. Read and Analyze source file
    let input_path = "../examples/dsbg.tect";
    let content = fs::read_to_string(input_path).expect("Failed to read dsbg.tect");
    let path = fs::canonicalize(PathBuf::from(input_path))?;
    let uri = Url::from_file_path(path).unwrap();

    let mut workspace = crate::analyzer::Workspace::new();
    workspace.analyze(uri, Some(content.clone()));
    let structure = &workspace.structure;

    // 2. Simulate Flow
    let mut flow = Flow::new(true);
    let graph = flow.simulate(structure);

    // 3. Serialize artifacts
    let formatter = serde_json::ser::PrettyFormatter::with_indent(b"    ");

    // A) Architecture JSON
    let mut arch_buf = Vec::new();
    let mut arch_ser = serde_json::Serializer::with_formatter(&mut arch_buf, formatter.clone());
    serde::Serialize::serialize(&graph, &mut arch_ser).unwrap();
    let arch_json = String::from_utf8(arch_buf).expect("Generated JSON was not valid UTF-8");

    // B) Functions JSON
    let mut functions: Vec<_> = structure.catalog.values().collect();
    functions.sort_by_key(|f| f.uid);

    let mut func_buf = Vec::new();
    let mut func_ser = serde_json::Serializer::with_formatter(&mut func_buf, formatter);
    serde::Serialize::serialize(&functions, &mut func_ser).unwrap();
    let func_json = String::from_utf8(func_buf).expect("Generated JSON was not valid UTF-8");

    // C) HTML Output
    let html_content = vis_js::generate_interactive_html(&graph);

    // 4. Save artifacts
    let output_dir = "../examples/test_outputs";
    fs::create_dir_all(output_dir)?;

    fs::write(format!("{}/architecture.json", output_dir), &arch_json)?;
    fs::write(format!("{}/functions.json", output_dir), &func_json)?;
    fs::write(format!("{}/architecture.html", output_dir), &html_content)?;

    // 5. Compare against expected_outputs
    assert_output("../examples/expected_outputs/architecture.json", arch_json);
    assert_output("../examples/expected_outputs/functions.json", func_json);
    // assert_output(
    //     "../examples/expected_outputs/architecture.html",
    //     html_content,
    // );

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
