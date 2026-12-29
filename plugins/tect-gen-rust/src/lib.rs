//! Rust code generation for Tect, and a small reference for plugin authors.
//!
//! The layout it plans, relative to the output directory:
//!
//! - `src/lib.rs`: a `pub mod` line for each group.
//! - `src/types.rs`: one `pub struct` per artifact.
//! - `src/functions.rs`: functions that belong to no group.
//! - `src/<group>/mod.rs`: the functions of a group.
//!
//! A function becomes `pub fn snake_case(inputs) -> Output { todo!() }`. A collection
//! input or output is a `Vec`. A function with several output branches returns a generated
//! `<Name>Outcome` enum with one variant per branch. Tect adds the link tags and places
//! the units; this crate only says what each symbol looks like.

use std::collections::BTreeMap;
use tect_plugin::{
    Describe, FilePlan, Function, GenerateRequest, GenerateResponse, GenerationModel, Port, Unit, UnitKind,
    PROTOCOL_VERSION,
};

const KEYWORDS: &[&str] = &[
    "as", "async", "await", "break", "const", "continue", "crate", "dyn", "else", "enum", "extern", "false", "fn",
    "for", "if", "impl", "in", "let", "loop", "match", "mod", "move", "mut", "pub", "ref", "return", "self",
    "Self", "static", "struct", "super", "trait", "true", "type", "unsafe", "use", "where", "while", "yield",
];

pub fn describe() -> Describe {
    Describe {
        protocol: PROTOCOL_VERSION,
        name: "tect-gen-rust".into(),
        language: "rust".into(),
        comment_prefix: "//".into(),
        options: vec![],
    }
}

/// `ParseFile` to `parse_file`, `HTTPServer` to `http_server`, keywords get a trailing `_`.
pub fn snake_case(name: &str) -> String {
    let chars: Vec<char> = name.chars().collect();
    let mut out = String::new();
    for (index, current) in chars.iter().enumerate() {
        if current.is_uppercase() && index > 0 {
            let previous = chars[index - 1];
            let next_is_lower = chars.get(index + 1).is_some_and(|c| c.is_lowercase());
            if previous.is_lowercase() || previous.is_ascii_digit() || (previous.is_uppercase() && next_is_lower) {
                out.push('_');
            }
        }
        out.extend(current.to_lowercase());
    }
    if KEYWORDS.contains(&out.as_str()) {
        out.push('_');
    }
    out
}

/// A Rust type name: `unused_error` becomes `UnusedError`, `HTMLIndex` is kept.
pub fn type_name(name: &str) -> String {
    name.split('_')
        .filter(|part| !part.is_empty())
        .map(|part| {
            let mut chars = part.chars();
            chars.next().map(|first| first.to_uppercase().chain(chars).collect::<String>()).unwrap_or_default()
        })
        .collect()
}

fn doc_lines(docs: Option<&str>) -> String {
    docs.map(|docs| docs.lines().map(|line| format!("/// {line}").trim_end().to_string() + "\n").collect())
        .unwrap_or_default()
}

fn rust_type(port: &Port) -> String {
    if port.collection {
        format!("Vec<{}>", type_name(&port.artifact))
    } else {
        type_name(&port.artifact)
    }
}

/// The type of what a branch returns: `()`, one type or a tuple.
fn branch_type(branch: &[Port]) -> String {
    match branch {
        [] => "()".into(),
        [one] => rust_type(one),
        many => format!("({})", many.iter().map(rust_type).collect::<Vec<_>>().join(", ")),
    }
}

/// Parameter names from the artifacts, numbered when an artifact is taken more than once.
fn parameter_names(inputs: &[Port]) -> Vec<String> {
    let mut seen: BTreeMap<String, usize> = BTreeMap::new();
    inputs
        .iter()
        .map(|port| {
            let base = snake_case(&port.artifact);
            let count = seen.entry(base.clone()).or_insert(0);
            *count += 1;
            if *count == 1 { base } else { format!("{base}_{count}") }
        })
        .collect()
}

fn outcome_name(function: &Function) -> String {
    format!("{}Outcome", type_name(&function.name))
}

fn outcome_enum(function: &Function) -> String {
    let name = outcome_name(function);
    let mut text = format!(
        "/// What `{}` can return, one variant per output branch.\n#[derive(Debug)]\npub enum {name} {{\n",
        snake_case(&function.name)
    );
    for (index, branch) in function.outputs.iter().enumerate() {
        text += &format!("    /// Output branch {index}.\n");
        match branch.as_slice() {
            [] => text += &format!("    Branch{index},\n"),
            ports => {
                let types: Vec<String> = ports.iter().map(rust_type).collect();
                text += &format!("    Branch{index}({}),\n", types.join(", "));
            }
        }
    }
    text + "}\n"
}

fn function_unit(function: &Function) -> Unit {
    // The function comes first: Tect puts the link tag above the unit, and the tag belongs
    // above the function. The outcome enum follows it.
    let mut text = doc_lines(function.docs.as_deref());
    if !function.expansion.is_empty() {
        if function.docs.is_some() {
            text += "///\n";
        }
        for expression in &function.expansion {
            text += &format!("/// Combines its inputs as {}.\n", expression.render(&function.inputs));
        }
    }
    let parameters: Vec<String> = parameter_names(&function.inputs)
        .iter()
        .zip(&function.inputs)
        .map(|(name, port)| format!("{name}: {}", rust_type(port)))
        .collect();
    let returns = match function.outputs.as_slice() {
        [] => String::new(),
        [only] => format!(" -> {}", branch_type(only)),
        _ => format!(" -> {}", outcome_name(function)),
    };
    text += "#[allow(unused_variables)]\n";
    text += &format!("pub fn {}({}){returns} {{\n    todo!()\n}}\n", snake_case(&function.name), parameters.join(", "));
    if function.outputs.len() > 1 {
        text += "\n";
        text += &outcome_enum(function);
    }
    Unit { kind: UnitKind::Function, name: function.name.clone(), text }
}

fn artifact_unit(artifact: &tect_plugin::Artifact) -> Unit {
    let text = format!(
        "{}#[derive(Debug, Clone, PartialEq, Eq)]\npub struct {};\n",
        doc_lines(artifact.docs.as_deref()),
        type_name(&artifact.name)
    );
    Unit { kind: UnitKind::Artifact, name: artifact.name.clone(), text }
}

fn functions_file(path: String, module_docs: &str, functions: &[&Function]) -> FilePlan {
    FilePlan {
        path,
        header: Some(format!("//! {module_docs}\n\nuse crate::types::*;\n")),
        units: functions.iter().map(|function| function_unit(function)).collect(),
    }
}

pub fn plan(model: &GenerationModel) -> Vec<FilePlan> {
    let mut files = Vec::new();

    files.push(FilePlan {
        path: "src/lib.rs".into(),
        header: Some("//! Generated from a Tect design.\n\npub mod functions;\npub mod types;\n".into()),
        units: model
            .groups
            .iter()
            .map(|group| Unit {
                kind: UnitKind::Group,
                name: group.name.clone(),
                text: format!("{}pub mod {};\n", doc_lines(group.docs.as_deref()), snake_case(&group.name)),
            })
            .collect(),
    });

    files.push(FilePlan {
        path: "src/types.rs".into(),
        header: Some("//! The data of the design.\n".into()),
        units: model.artifacts.iter().map(artifact_unit).collect(),
    });

    let ungrouped: Vec<&Function> = model.functions.iter().filter(|f| f.group.is_none()).collect();
    files.push(functions_file("src/functions.rs".into(), "Functions that belong to no group.", &ungrouped));

    for group in &model.groups {
        let members: Vec<&Function> =
            model.functions.iter().filter(|f| f.group.as_deref() == Some(group.name.as_str())).collect();
        files.push(functions_file(
            format!("src/{}/mod.rs", snake_case(&group.name)),
            &format!("The `{}` group.", group.name),
            &members,
        ));
    }
    files
}

pub fn generate(request: &GenerateRequest) -> GenerateResponse {
    GenerateResponse { files: plan(&request.model), diagnostics: vec![] }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tect_plugin::{Artifact, ArtifactKind, Expansion, Group};

    fn port(artifact: &str, collection: bool) -> Port {
        Port { artifact: artifact.into(), collection }
    }

    fn function(name: &str, inputs: Vec<Port>, outputs: Vec<Vec<Port>>) -> Function {
        Function {
            name: name.into(),
            group: None,
            docs: None,
            inputs,
            expansion: vec![],
            outputs,
            next: BTreeMap::new(),
        }
    }

    #[test]
    fn names_become_snake_case() {
        for (name, expected) in [
            ("Parse", "parse"),
            ("ParseFile", "parse_file"),
            ("HTTPServer", "http_server"),
            ("GetId", "get_id"),
            ("Load2Files", "load2_files"),
            ("Match", "match_"),
            ("Type", "type_"),
            ("already_snake", "already_snake"),
        ] {
            assert_eq!(snake_case(name), expected, "{name}");
        }
    }

    #[test]
    fn type_names_are_upper_camel_case() {
        for (name, expected) in [("Page", "Page"), ("HTMLIndex", "HTMLIndex"), ("unused_error", "UnusedError"), ("a_b_c", "ABC")] {
            assert_eq!(type_name(name), expected, "{name}");
        }
        let text = artifact_unit(&Artifact { name: "bad_page".into(), kind: ArtifactKind::Error, docs: None }).text;
        assert!(text.ends_with("pub struct BadPage;\n"), "{text}");
        assert_eq!(rust_type(&port("bad_page", true)), "Vec<BadPage>");
    }

    #[test]
    fn a_function_returns_its_only_branch_directly() {
        let unit = function_unit(&function(
            "Parse",
            vec![port("Page", true), port("Page", false), port("Config", false)],
            vec![vec![port("Doc", false), port("Index", true)]],
        ));
        assert_eq!(unit.kind, UnitKind::Function);
        assert_eq!(
            unit.text,
            "#[allow(unused_variables)]\npub fn parse(page: Vec<Page>, page_2: Page, config: Config) -> (Doc, Vec<Index>) {\n    todo!()\n}\n"
        );
    }

    #[test]
    fn several_branches_become_an_outcome_enum() {
        let mut parse = function(
            "Parse",
            vec![port("A", true), port("B", true)],
            vec![vec![port("Page", false)], vec![port("BadPage", false), port("Hint", true)], vec![]],
        );
        parse.docs = Some("Reads a page.".into());
        parse.expansion = vec![Expansion::Zip(vec![Expansion::Input(0), Expansion::Input(1)])];
        let text = function_unit(&parse).text;
        assert!(text.contains("pub enum ParseOutcome {"), "{text}");
        assert!(text.find("pub fn parse").unwrap() < text.find("pub enum").unwrap(), "{text}");
        assert!(text.contains("    Branch0(Page),"), "{text}");
        assert!(text.contains("    Branch1(BadPage, Vec<Hint>),"), "{text}");
        assert!(text.contains("    Branch2,"), "{text}");
        assert!(text.contains("/// Reads a page.\n///\n/// Combines its inputs as (A ~ B).\n"), "{text}");
        assert!(text.contains("pub fn parse(a: Vec<A>, b: Vec<B>) -> ParseOutcome {"), "{text}");
    }

    #[test]
    fn a_function_without_outputs_returns_nothing() {
        let text = function_unit(&function("Log", vec![port("Line", false)], vec![])).text;
        assert!(text.ends_with("pub fn log(line: Line) {\n    todo!()\n}\n"), "{text}");
    }

    #[test]
    fn the_plan_follows_the_layout() {
        let model = GenerationModel {
            groups: vec![Group { name: "Parsing".into(), docs: Some("Turns files into pages.".into()) }],
            artifacts: vec![Artifact { name: "Page".into(), kind: ArtifactKind::Variable, docs: Some("A page.".into()) }],
            functions: vec![
                Function { group: Some("Parsing".into()), ..function("Parse", vec![], vec![]) },
                function("Render", vec![], vec![]),
            ],
        };
        let files = plan(&model);
        let paths: Vec<&str> = files.iter().map(|f| f.path.as_str()).collect();
        assert_eq!(paths, ["src/lib.rs", "src/types.rs", "src/functions.rs", "src/parsing/mod.rs"]);
        assert_eq!(files[0].units[0].text, "/// Turns files into pages.\npub mod parsing;\n");
        assert_eq!(files[1].units[0].text, "/// A page.\n#[derive(Debug, Clone, PartialEq, Eq)]\npub struct Page;\n");
        assert_eq!(files[2].units[0].name, "Render");
        assert_eq!(files[3].units[0].name, "Parse");
    }

    #[test]
    fn describe_reports_the_protocol_and_comment_leader() {
        let description = describe();
        assert_eq!(description.protocol, PROTOCOL_VERSION);
        assert_eq!(description.comment_prefix, "//");
    }
}
