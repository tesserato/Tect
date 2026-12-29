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

/// `*` and `~` combine inputs, parentheses group, and a comma separates items.
#[test]
fn input_operators_parse_and_commas_stay_separators() {
    for input in [
        "function Combine Paragraph * Annotation\n    > Req",
        "function Combine Paragraph ~ Annotation\n    > Req",
        "function Combine A * B * C, Config\n    > Req",
        "function Combine (A ~ B) * C\n    > Req",
        "function Combine ((A ~ B) * C) ~ (D * E)\n    > Req",
        "function Combine zip, product\n    > Req",
    ] {
        assert!(TectParser::parse(Rule::program, input).is_ok(), "{input:?}");
    }
    for input in ["function F A *\n    > Req", "function F (A * B\n    > Req", "function F * A\n    > Req"] {
        assert!(TectParser::parse(Rule::program, input).is_err(), "{input:?}");
    }
    let combined = TectParser::parse(Rule::program, "function F A ~ B, C").unwrap().next().unwrap();
    assert_eq!(combined.into_inner().flatten().filter(|p| p.as_rule() == Rule::combination).count(), 1);
    let separate = TectParser::parse(Rule::program, "function F A, B, C").unwrap().next().unwrap();
    assert_eq!(separate.into_inner().flatten().filter(|p| p.as_rule() == Rule::combination).count(), 0);
}

#[test]
fn the_analyzer_numbers_inputs_across_groups_and_reports_mixed_operators() {
    use crate::combine::ExpansionExpr::{Input, Product, Zip};
    let workspace = crate::tests::common::analyze_files("input-expr", &[("root.tect", "\
variable A
variable B
variable C
variable D
function F (A ~ B) * C, D
")], "root.tect");
    let function = workspace.structure.catalog.get("F").unwrap();
    assert_eq!(function.consumes.len(), 4);
    assert_eq!(function.expansion, [Product(vec![Zip(vec![Input(0), Input(1)]), Input(2)])]);

    let workspace = crate::tests::common::analyze_files("input-mixed", &[("root.tect", "\
variable A
variable B
variable C
function F A * B ~ C
")], "root.tect");
    assert!(workspace.structure.diagnostics.iter().any(|d| d.message.contains("Mixed operators")));
}

#[test]
fn the_formatter_normalizes_operators_and_keeps_groups() {
    let source = "variable A\nvariable B\nvariable C\nfunction Combine   (A~B)*C ,A\n    > A\n";
    let formatted = crate::formatter::format_tect_source(source).expect("formats");
    assert!(formatted.contains("function Combine (A ~ B) * C, A"), "{formatted}");
}
