//! Messages exchanged between `tect gen` and a language plugin.
//!
//! A plugin is an executable named `tect-gen-<language>` with two commands:
//!
//! - `describe` prints a [`Describe`] as JSON on stdout.
//! - `generate` reads a [`GenerateRequest`] as JSON on stdin and prints a
//!   [`GenerateResponse`] on stdout.
//!
//! Tect owns the files: it writes the tag line above each unit, appends units that are
//! missing and never touches code that is already there. A plugin only says what each
//! symbol looks like. The protocol is described in `docs/plugins/PROTOCOL.md`.

use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// The protocol version this crate speaks. A plugin reporting another version is refused.
pub const PROTOCOL_VERSION: u32 = 1;

/// What a plugin answers to `describe`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Describe {
    pub protocol: u32,
    pub name: String,
    pub language: String,
    /// The line-comment leader of the language, used for the tag lines (`//`, `#`, `--`).
    pub comment_prefix: String,
    #[serde(default)]
    pub options: Vec<OptionInfo>,
}

/// An option the plugin understands, passed with `tect gen --option name=value`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OptionInfo {
    pub name: String,
    pub description: String,
}

/// The input of `generate`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GenerateRequest {
    pub protocol: u32,
    pub model: GenerationModel,
    #[serde(default)]
    pub options: BTreeMap<String, String>,
}

/// The design, reduced to what code generation needs. The entry point is not in it.
#[derive(Debug, Default, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GenerationModel {
    pub groups: Vec<Group>,
    pub artifacts: Vec<Artifact>,
    pub functions: Vec<Function>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Group {
    pub name: String,
    pub docs: Option<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ArtifactKind {
    Constant,
    Variable,
    Error,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Artifact {
    pub name: String,
    pub kind: ArtifactKind,
    pub docs: Option<String>,
}

/// One input or output of a function.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Port {
    pub artifact: String,
    /// `[Artifact]` in the design.
    pub collection: bool,
}

/// How the inputs of a function combine, over their positions in `Function::inputs`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Expansion {
    Input(usize),
    /// Every combination of the operands (`*`).
    Product(Vec<Expansion>),
    /// The operands paired by position (`~`).
    Zip(Vec<Expansion>),
}

impl Expansion {
    /// The expression as the design writes it, with input names.
    pub fn render(&self, inputs: &[Port]) -> String {
        let join = |operands: &[Expansion], operator: &str| {
            let parts: Vec<String> = operands.iter().map(|o| o.render(inputs)).collect();
            format!("({})", parts.join(operator))
        };
        match self {
            Self::Input(index) => inputs
                .get(*index)
                .map_or_else(|| format!("#{index}"), |port| port.artifact.clone()),
            Self::Product(operands) => join(operands, " * "),
            Self::Zip(operands) => join(operands, " ~ "),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Function {
    pub name: String,
    pub group: Option<String>,
    pub docs: Option<String>,
    pub inputs: Vec<Port>,
    /// One expression per comma-separated input item that has an operator.
    #[serde(default)]
    pub expansion: Vec<Expansion>,
    /// What the function can return, one list per output branch (`>` and `|`).
    pub outputs: Vec<Vec<Port>>,
    /// Explicit successors by output branch index.
    #[serde(default)]
    pub next: BTreeMap<usize, String>,
}

/// What a plugin answers to `generate`.
#[derive(Debug, Default, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GenerateResponse {
    pub files: Vec<FilePlan>,
    /// Messages for the person running `tect gen`.
    #[serde(default)]
    pub diagnostics: Vec<String>,
}

/// A file the plugin wants, with its symbols in order.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FilePlan {
    /// Relative to the output directory, with forward slashes.
    pub path: String,
    /// Written once, when the file is created (imports, module documentation).
    #[serde(default)]
    pub header: Option<String>,
    pub units: Vec<Unit>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum UnitKind {
    Function,
    Artifact,
    Group,
}

/// The code of one symbol, without its tag line: Tect adds that.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Unit {
    pub kind: UnitKind,
    /// The name in the design.
    pub name: String,
    pub text: String,
}

#[cfg(test)]
mod tests {
    use super::*;

    fn port(artifact: &str, collection: bool) -> Port {
        Port { artifact: artifact.into(), collection }
    }

    #[test]
    fn expansions_render_as_the_design_writes_them() {
        let inputs = [port("A", true), port("B", true), port("C", true)];
        let expression = Expansion::Product(vec![
            Expansion::Zip(vec![Expansion::Input(0), Expansion::Input(1)]),
            Expansion::Input(2),
        ]);
        assert_eq!(expression.render(&inputs), "((A ~ B) * C)");
        assert_eq!(Expansion::Input(9).render(&inputs), "#9");
    }

    #[test]
    fn messages_keep_their_wire_format() {
        let request = GenerateRequest {
            protocol: PROTOCOL_VERSION,
            model: GenerationModel {
                groups: vec![],
                artifacts: vec![Artifact { name: "Page".into(), kind: ArtifactKind::Variable, docs: None }],
                functions: vec![Function {
                    name: "Parse".into(),
                    group: None,
                    docs: None,
                    inputs: vec![port("Page", true)],
                    expansion: vec![Expansion::Zip(vec![Expansion::Input(0)])],
                    outputs: vec![vec![port("Page", false)]],
                    next: BTreeMap::new(),
                }],
            },
            options: BTreeMap::new(),
        };
        let text = serde_json::to_string(&request).unwrap();
        assert!(text.contains(r#""kind":"variable""#), "{text}");
        assert!(text.contains(r#""expansion":[{"zip":[{"input":0}]}]"#), "{text}");
        assert_eq!(serde_json::from_str::<GenerateRequest>(&text).unwrap(), request);
    }

    #[test]
    fn optional_fields_may_be_left_out() {
        let describe: Describe = serde_json::from_str(
            r#"{"protocol":1,"name":"x","language":"go","comment_prefix":"//"}"#,
        )
        .unwrap();
        assert!(describe.options.is_empty());
        let response: GenerateResponse = serde_json::from_str(
            r#"{"files":[{"path":"a.go","units":[{"kind":"function","name":"F","text":"func f() {}"}]}]}"#,
        )
        .unwrap();
        assert_eq!(response.files[0].header, None);
        assert!(response.diagnostics.is_empty());
    }
}
