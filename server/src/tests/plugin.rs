//! Plugin protocol host, model and weaving.

use super::common::analyze_files;
use crate::links::check::Design;
use crate::links::tag::TagKind;
use crate::plugin::host::{describe, find_plugin, generate, PluginProcess};
use crate::plugin::model::from_structure;
use crate::plugin::run::{plan, write};
use crate::plugin::weave::weave;
use anyhow::{bail, Result};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::PathBuf;
use tect_plugin::{
    ArtifactKind, Describe, Expansion, FilePlan, GenerateRequest, GenerateResponse, GenerationModel, Unit,
    UnitKind, PROTOCOL_VERSION,
};

fn unit(kind: UnitKind, name: &str, text: &str) -> Unit {
    Unit { kind, name: name.into(), text: text.into() }
}

fn design() -> Design {
    Design {
        functions: [("Parse", "11111111"), ("Render", "22222222")]
            .into_iter()
            .map(|(name, fingerprint)| (name.to_string(), fingerprint.to_string()))
            .collect(),
        artifacts: ["Page".to_string()].into(),
        groups: BTreeSet::new(),
    }
}

fn file() -> FilePlan {
    FilePlan {
        path: "src/a.rs".into(),
        header: Some("//! Generated.\nuse crate::types::*;\n".into()),
        units: vec![
            unit(UnitKind::Artifact, "Page", "pub struct Page;\n"),
            unit(UnitKind::Function, "Parse", "pub fn parse() {\n    todo!()\n}\n"),
        ],
    }
}

fn sym(kind: TagKind, name: &str) -> (TagKind, String) {
    (kind, name.to_string())
}

#[test]
fn a_new_file_gets_its_header_and_every_unit_under_a_tag() {
    let woven = weave(None, &file(), "//", &design());
    assert_eq!(
        woven.text,
        "//! Generated.\nuse crate::types::*;\n\n// tect: artifact Page\npub struct Page;\n\n\
         // tect: function Parse #11111111\npub fn parse() {\n    todo!()\n}\n"
    );
    assert!(woven.created);
    assert_eq!(woven.added, [sym(TagKind::Artifact, "Page"), sym(TagKind::Function, "Parse")]);
    assert!(woven.kept.is_empty() && woven.outdated.is_empty());
}

#[test]
fn weaving_twice_changes_nothing() {
    let first = weave(None, &file(), "//", &design());
    let second = weave(Some(&first.text), &file(), "//", &design());
    assert_eq!(second.text, first.text);
    assert!(!second.changed(Some(&first.text)));
    assert!(second.added.is_empty() && !second.created);
    assert_eq!(second.kept.len(), 2);
}

#[test]
fn code_written_by_the_user_survives_and_new_units_are_appended() {
    let first = weave(None, &file(), "//", &design());
    let edited = first.text.replace("todo!()", "let x = 1; x");
    let mut grown = file();
    grown.units.push(unit(UnitKind::Function, "Render", "pub fn render() {}"));
    let woven = weave(Some(&edited), &grown, "//", &design());
    assert!(woven.text.starts_with(&edited), "existing text is untouched");
    assert!(woven.text.ends_with("\n\n// tect: function Render #22222222\npub fn render() {}\n"));
    assert_eq!(woven.added, [sym(TagKind::Function, "Render")]);
}

#[test]
fn a_changed_contract_is_reported_and_not_rewritten() {
    let first = weave(None, &file(), "//", &design());
    let mut changed = design();
    changed.functions.insert("Parse".into(), "99999999".into());
    let woven = weave(Some(&first.text), &file(), "//", &changed);
    assert_eq!(woven.text, first.text);
    assert_eq!(woven.outdated, [sym(TagKind::Function, "Parse")]);
}

#[test]
fn appended_code_follows_the_line_endings_and_tags_of_the_file() {
    let existing = "# my module\r\n# tect: function Parse #11111111\r\ndef parse(): pass";
    let plan = FilePlan {
        path: "a.py".into(),
        header: None,
        units: vec![
            unit(UnitKind::Function, "Parse", "def parse(): ..."),
            unit(UnitKind::Function, "Render", "def render():\n    ...\n"),
        ],
    };
    let woven = weave(Some(existing), &plan, "#", &design());
    assert_eq!(
        woven.text,
        "# my module\r\n# tect: function Parse #11111111\r\ndef parse(): pass\r\n\r\n\
         # tect: function Render #22222222\r\ndef render():\r\n    ...\r\n"
    );
    assert!(!woven.text.replace("\r\n", "").contains('\n'), "no bare line feeds");
}

#[test]
fn an_empty_existing_file_and_repeated_units_are_handled() {
    let plan = FilePlan {
        path: "a.rs".into(),
        header: Some("//! Header\n".into()),
        units: vec![unit(UnitKind::Group, "G", "pub mod g;"), unit(UnitKind::Group, "G", "pub mod g;")],
    };
    let woven = weave(Some(""), &plan, "//", &design());
    assert_eq!(woven.text, "// tect: group G\npub mod g;\n", "the header is for new files only");
    assert_eq!(woven.added.len(), 1);
}

// --- the model ---

#[test]
fn the_model_describes_the_design_without_the_entry_point() {
    let source = "\
# The page.
variable Page
error BadPage
group Parsing
function main
    > [Page]
# Reads a page.
Parsing function Parse [Page] ~ [Page], Page
    > Page
    | BadPage
";
    let workspace = analyze_files("plugin-model", &[("root.tect", source)], "root.tect");
    let model = from_structure(&workspace.structure);
    assert_eq!(model.groups.iter().map(|g| g.name.as_str()).collect::<Vec<_>>(), ["Parsing"]);
    let kinds: Vec<_> = model.artifacts.iter().map(|a| (a.name.as_str(), a.kind)).collect();
    assert_eq!(kinds, [("BadPage", ArtifactKind::Error), ("Page", ArtifactKind::Variable)]);
    assert_eq!(model.artifacts[1].docs.as_deref(), Some("The page."));
    assert_eq!(model.functions.len(), 1);
    let parse = &model.functions[0];
    assert_eq!((parse.name.as_str(), parse.group.as_deref()), ("Parse", Some("Parsing")));
    assert_eq!(parse.docs.as_deref(), Some("Reads a page."));
    assert_eq!(parse.inputs.iter().map(|p| p.collection).collect::<Vec<_>>(), [true, true, false]);
    assert_eq!(parse.expansion, [Expansion::Zip(vec![Expansion::Input(0), Expansion::Input(1)])]);
    assert_eq!(parse.outputs.len(), 2);
    assert_eq!(parse.outputs[1][0].artifact, "BadPage");
}

// --- the host ---

struct Fake {
    describe: Describe,
    response: GenerateResponse,
}

impl Fake {
    fn new(response: GenerateResponse) -> Self {
        Self {
            describe: Describe {
                protocol: PROTOCOL_VERSION,
                name: "fake".into(),
                language: "fake".into(),
                comment_prefix: "//".into(),
                options: vec![],
            },
            response,
        }
    }
}

impl PluginProcess for Fake {
    fn call(&self, command: &str, input: &[u8]) -> Result<Vec<u8>> {
        match command {
            "describe" => Ok(serde_json::to_vec(&self.describe)?),
            "generate" => {
                let request: GenerateRequest = serde_json::from_slice(input)?;
                assert_eq!(request.protocol, PROTOCOL_VERSION);
                assert_eq!(request.options.get("flavor").map(String::as_str), Some("mild"));
                Ok(serde_json::to_vec(&self.response)?)
            }
            other => bail!("unknown command {other}"),
        }
    }
}

struct Broken(&'static [u8]);

impl PluginProcess for Broken {
    fn call(&self, _: &str, _: &[u8]) -> Result<Vec<u8>> {
        Ok(self.0.to_vec())
    }
}

#[test]
fn the_host_refuses_another_protocol_version_and_bad_json() {
    let mut other = Fake::new(GenerateResponse::default());
    other.describe.protocol = PROTOCOL_VERSION + 1;
    let message = describe(&other).unwrap_err().to_string();
    assert!(message.contains(&format!("protocol {}", PROTOCOL_VERSION + 1)), "{message}");
    assert!(message.contains(&format!("speaks protocol {PROTOCOL_VERSION}")), "{message}");

    let message = describe(&Broken(b"not json")).unwrap_err().to_string();
    assert!(message.contains("invalid JSON"), "{message}");
    let request = GenerateRequest { protocol: PROTOCOL_VERSION, model: GenerationModel::default(), options: BTreeMap::new() };
    assert!(generate(&Broken(b"{}"), &request).is_err());
}

fn scratch(label: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("tect-plugin-{label}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn options() -> BTreeMap<String, String> {
    BTreeMap::from([("flavor".to_string(), "mild".to_string())])
}

#[test]
fn a_run_plans_then_writes_and_a_second_run_changes_nothing() {
    let out = scratch("run");
    let fake = Fake::new(GenerateResponse { files: vec![file()], diagnostics: vec!["hello".into()] });
    let first = plan(&fake, GenerationModel::default(), options(), &design(), &out).unwrap();
    assert_eq!(first.diagnostics, ["hello"]);
    assert!(first.files[0].changed());
    assert!(!out.join("src/a.rs").exists(), "planning writes nothing");
    write(&first).unwrap();
    let written = fs::read_to_string(out.join("src/a.rs")).unwrap();
    assert!(written.contains("// tect: function Parse #11111111"));

    let second = plan(&fake, GenerationModel::default(), options(), &design(), &out).unwrap();
    assert!(!second.files[0].changed());
    write(&second).unwrap();
    assert_eq!(fs::read_to_string(out.join("src/a.rs")).unwrap(), written);
}

#[test]
fn plugin_paths_cannot_leave_the_output_directory() {
    let out = scratch("paths");
    for path in ["../evil.rs", "/etc/passwd", "a/../../b.rs", "", "C:/x.rs"] {
        let response = GenerateResponse {
            files: vec![FilePlan { path: path.into(), header: None, units: vec![] }],
            diagnostics: vec![],
        };
        let result = plan(&Fake::new(response), GenerationModel::default(), options(), &design(), &out);
        assert!(result.is_err(), "{path:?} was accepted");
    }
    let twice = GenerateResponse { files: vec![file(), file()], diagnostics: vec![] };
    let message = plan(&Fake::new(twice), GenerationModel::default(), options(), &design(), &out)
        .unwrap_err()
        .to_string();
    assert!(message.contains("twice"), "{message}");
}

#[test]
fn a_missing_plugin_is_explained() {
    let message = find_plugin("no-such-language-xyz", None).unwrap_err().to_string();
    assert!(message.contains("tect-gen-no-such-language-xyz") && message.contains("--plugin"), "{message}");
    assert!(find_plugin("x", Some(&PathBuf::from("definitely/not/here"))).is_err());
}

#[test]
fn the_gen_command_parses() {
    use crate::{Cli, Commands};
    use clap::Parser;
    let cli = Cli::try_parse_from([
        "tect", "gen", "d.tect", "--lang", "rust", "-o", "out", "--option", "a=b", "--option", "c=d", "--dry-run",
    ])
    .unwrap();
    match cli.command {
        Some(Commands::Gen { lang, options, dry_run, plugin, .. }) => {
            assert_eq!((lang.as_str(), dry_run, plugin), ("rust", true, None));
            assert_eq!(options, ["a=b", "c=d"]);
        }
        _ => panic!("expected gen"),
    }
}
