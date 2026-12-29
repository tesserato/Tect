use crate::analyzer::{Rule, TectParser, Workspace};
use pest::Parser;
use tower_lsp::lsp_types::Url;

/// Verifies that data artifacts can be defined correctly.
#[test]
fn test_parse_data_definition() {
    let input = "constant Settings";
    let pair = TectParser::parse(Rule::program, input);
    assert!(pair.is_ok());
}

/// Verifies that functions parse correctly without parentheses.
#[test]
fn test_parse_function_no_parens() {
    let input = "function Login Credentials\n > Session";
    let pair = TectParser::parse(Rule::program, input);
    assert!(pair.is_ok());
}

/// Ensures leading documentation comments are captured and associated.
#[test]
fn test_doc_comment_association() {
    let input = "# Doc 1\n# Doc 2\nconstant Credentials";
    let mut a = Workspace::new();
    let uri = Url::parse("file:///test.tect").unwrap();
    // analyze modifies structure in-place
    a.analyze(uri, Some(input.to_string()));

    let s = a.structure.artifacts.get("Credentials").unwrap();

    let docs = match s {
        crate::models::Kind::Constant(c) => c.documentation.as_ref().unwrap(),
        _ => panic!("Expected constant artifact"),
    };
    assert!(docs.contains("Doc 1") && docs.contains("Doc 2"));
}

/// Validates that vertical whitespace separates documentation blocks.
#[test]
fn test_strict_newline_doc_separation() {
    let input = "# Header\n\n# Doc\nconstant C";
    let mut a = Workspace::new();
    let uri = Url::parse("file:///test.tect").unwrap();
    a.analyze(uri, Some(input.to_string()));

    let s = a.structure.artifacts.get("C").unwrap();

    let docs = match s {
        crate::models::Kind::Constant(c) => c.documentation.as_ref().unwrap(),
        _ => panic!("Expected constant artifact"),
    };
    assert!(!docs.contains("Header") && docs.contains("Doc"));
}

/// Verifies that lowercase identifiers are allowed (no strict PascalCase enforcement).
#[test]
fn test_lowercase_allowed() {
    let input = "constant credentials";
    let pair = TectParser::parse(Rule::program, input);
    assert!(pair.is_ok());
}

/// Standalone function-name steps are no longer part of the source grammar.
#[test]
fn legacy_linear_flow_steps_are_rejected() {
    let input = "function main\\n    > Value\\n\\nDoSomething\\n";
    assert!(TectParser::parse(Rule::program, input).is_err());
}

/// A keyword ends at a word boundary, so it cannot be the start of another name.
#[test]
fn keywords_followed_by_name_characters_are_not_keywords() {
    for input in ["variableX", "functionality Req", "errorReply", "constants Config", "importFile"] {
        assert!(
            TectParser::parse(Rule::program, input).is_err(),
            "{input:?} must not parse as a keyword plus a name"
        );
    }
    let accepted = "variable Req\nerror errorReply\nfunction nextStep Req\n    > Req next nextStep\n";
    assert!(TectParser::parse(Rule::program, accepted).is_ok());
}
