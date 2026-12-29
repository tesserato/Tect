//! Link tags and contract fingerprints.

use super::common::analyze_files;
use crate::links::contract::fingerprint;
use crate::links::tag::{parse_line, parse_text, restamp, Tag, TagKind};

fn tag(kind: TagKind, name: &str, fingerprint: Option<&str>, line: usize) -> Tag {
    Tag { kind, name: name.to_string(), fingerprint: fingerprint.map(str::to_string), line }
}

#[test]
fn tags_are_read_in_any_comment_syntax() {
    for (text, expected) in [
        ("// tect: function Parse #3fa91c20", tag(TagKind::Function, "Parse", Some("3fa91c20"), 1)),
        ("# tect: artifact Page", tag(TagKind::Artifact, "Page", None, 1)),
        ("-- tect: group Parsing", tag(TagKind::Group, "Parsing", None, 1)),
        ("    /// tect: function Load_2", tag(TagKind::Function, "Load_2", None, 1)),
        ("<!-- tect: function A -->", tag(TagKind::Function, "A", None, 1)),
        ("/* tect: function A */", tag(TagKind::Function, "A", None, 1)),
        ("//tect:function A", tag(TagKind::Function, "A", None, 1)),
        ("tect: function Bare", tag(TagKind::Function, "Bare", None, 1)),
        ("// tect: function A #3fa91c20 reviewed", tag(TagKind::Function, "A", Some("3fa91c20"), 1)),
        ("// tect: function A\r", tag(TagKind::Function, "A", None, 1)),
    ] {
        assert_eq!(parse_line(text, 1), Some(expected), "{text:?}");
    }
}

#[test]
fn only_a_tag_on_its_own_line_counts() {
    for text in [
        "let x = 1; // tect: function A",
        "// see tect: function A",
        "// tect: method A",
        "// tect: function 9A",
        "// tect function A",
        "// TECT: function A",
        "tect: function",
        "",
    ] {
        assert_eq!(parse_line(text, 1), None, "{text:?}");
    }
    // A malformed fingerprint is ignored, the tag itself stands.
    assert_eq!(parse_line("// tect: function A #xyz", 1), Some(tag(TagKind::Function, "A", None, 1)));
    assert_eq!(parse_line("// tect: function A #3FA91C20", 1), Some(tag(TagKind::Function, "A", None, 1)));
}

#[test]
fn parse_text_numbers_lines_from_one() {
    let text = "fn a() {}\n// tect: function A\nfn a() {}\r\n\n# tect: artifact B #00000000\n";
    assert_eq!(
        parse_text(text),
        [tag(TagKind::Function, "A", None, 2), tag(TagKind::Artifact, "B", Some("00000000"), 5)]
    );
}

#[test]
fn restamp_rewrites_only_the_fingerprint() {
    for (line, expected) in [
        ("// tect: function A", "// tect: function A #0000abcd"),
        ("// tect: function A #11111111", "// tect: function A #0000abcd"),
        ("  # tect: function A #11111111 reviewed\r\n", "  # tect: function A #0000abcd reviewed\r\n"),
        ("/* tect: function A */", "/* tect: function A #0000abcd */"),
    ] {
        assert_eq!(restamp(line, "0000abcd").as_deref(), Some(expected), "{line:?}");
    }
    assert_eq!(restamp("fn a() {}", "0000abcd"), None);
}

fn fingerprint_of(label: &str, source: &str) -> String {
    let workspace = analyze_files(label, &[("root.tect", source)], "root.tect");
    let function = workspace.structure.catalog.get("F").expect("F is defined");
    fingerprint(function)
}

const BASE: &str = "\
variable A
variable B
variable C
error Bad
function F A, B
    > C
    | Bad
";

#[test]
fn the_fingerprint_is_eight_hex_digits_and_stable() {
    let first = fingerprint_of("fp-stable-1", BASE);
    assert_eq!(first.len(), 8);
    assert!(first.chars().all(|c| c.is_ascii_hexdigit()));
    assert_eq!(first, fingerprint_of("fp-stable-2", BASE));
}

#[test]
fn the_fingerprint_ignores_everything_but_the_contract() {
    let reordered = "\
error Bad
variable C
variable B
variable A
# Documented now.
function F A, B
    > C
    | Bad
";
    assert_eq!(fingerprint_of("fp-order", BASE), fingerprint_of("fp-order-2", reordered));
}

#[test]
fn the_fingerprint_changes_with_the_contract() {
    let base = fingerprint_of("fp-base", BASE);
    for (label, changed) in [
        ("fp-input", BASE.replace("F A, B", "F A")),
        ("fp-input-order", BASE.replace("F A, B", "F B, A")),
        ("fp-collection", BASE.replace("F A, B", "F [A], B")),
        ("fp-product", BASE.replace("F A, B", "F [A] * [B]")),
        ("fp-zip", BASE.replace("F A, B", "F [A] ~ [B]")),
        ("fp-branch", BASE.replace("    | Bad\n", "")),
        ("fp-output", BASE.replace("> C", "> A")),
    ] {
        assert_ne!(base, fingerprint_of(label, &changed), "{label}");
    }
    assert_ne!(
        fingerprint_of("fp-product-only", &BASE.replace("F A, B", "F [A] * [B]")),
        fingerprint_of("fp-zip-only", &BASE.replace("F A, B", "F [A] ~ [B]")),
    );
}

// --- scanning, checking and accepting ---

use crate::links::accept::{apply, outdated};
use crate::links::check::{check, function_states, Design, LinkState};
use crate::links::scan::{scan, FileTag};
use crate::models::DiagnosticCode;
use std::fs;
use std::path::{Path, PathBuf};

fn scratch(label: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("tect-links-{label}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn write(dir: &Path, name: &str, content: impl AsRef<[u8]>) -> PathBuf {
    let path = dir.join(name);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(&path, content).unwrap();
    path
}

#[test]
fn the_scan_reads_source_and_skips_what_is_not() {
    let dir = scratch("scan");
    write(&dir, "src/a.rs", "// tect: function A\nfn a() {}\n// tect: artifact B\n");
    write(&dir, "src/b.py", "# tect: function C #0123abcd\n");
    write(&dir, ".gitignore", "ignored/\n");
    write(&dir, "ignored/x.rs", "// tect: function Ignored\n");
    write(&dir, ".hidden/y.rs", "// tect: function Hidden\n");
    write(&dir, "blob.bin", b"// tect: function Binary\n\0\x01");
    write(&dir, "big.txt", format!("// tect: function Big\n{}", "x".repeat(1024 * 1024 + 1)));
    write(&dir, "latin1.txt", b"// tect: function Latin\n\xe9");
    let found = scan(std::slice::from_ref(&dir)).unwrap();
    let seen: Vec<(String, String, usize)> = found
        .iter()
        .map(|t| {
            let file = t.file.strip_prefix(&dir).unwrap().to_string_lossy().replace('\\', "/");
            (file, t.tag.name.clone(), t.tag.line)
        })
        .collect();
    assert_eq!(
        seen,
        [("src/a.rs".into(), "A".into(), 1), ("src/a.rs".into(), "B".into(), 3), ("src/b.py".into(), "C".into(), 1)]
    );
    assert_eq!(scan(&[dir.clone(), dir.join("src")]).unwrap(), found, "overlapping roots do not repeat tags");
}

fn design() -> Design {
    Design {
        functions: [("Parse", "11111111"), ("Render", "22222222"), ("Load", "33333333")]
            .into_iter()
            .map(|(name, fingerprint)| (name.to_string(), fingerprint.to_string()))
            .collect(),
        artifacts: ["Page".to_string()].into(),
        groups: ["Parsing".to_string()].into(),
    }
}

fn located(file: &str, line: usize, kind: TagKind, name: &str, fingerprint: Option<&str>) -> FileTag {
    FileTag { file: file.into(), tag: tag(kind, name, fingerprint, line) }
}

#[test]
fn every_mismatch_has_its_own_finding() {
    let tags = [
        located("a.rs", 1, TagKind::Function, "Parse", Some("11111111")),
        located("a.rs", 9, TagKind::Function, "Render", Some("deadbeef")),
        located("b.rs", 2, TagKind::Function, "Render", None),
        located("b.rs", 5, TagKind::Function, "Gone", None),
        located("b.rs", 7, TagKind::Artifact, "Page", None),
        located("b.rs", 8, TagKind::Group, "Nope", None),
    ];
    let findings: Vec<(DiagnosticCode, Option<String>)> =
        check(&design(), &tags).into_iter().map(|f| (f.code, f.location)).collect();
    assert_eq!(
        findings,
        [
            (DiagnosticCode::LinkOutdated, Some("a.rs:9".into())),
            (DiagnosticCode::LinkDuplicate, Some("b.rs:2".into())),
            (DiagnosticCode::LinkOrphan, Some("b.rs:5".into())),
            (DiagnosticCode::LinkOrphan, Some("b.rs:8".into())),
            (DiagnosticCode::LinkUnmapped, None),
        ]
    );
    let unmapped = check(&design(), &tags).pop().unwrap();
    assert!(unmapped.message.contains("'Load'"), "{}", unmapped.message);
}

#[test]
fn a_fully_linked_design_has_no_findings() {
    let tags = [
        located("a.rs", 1, TagKind::Function, "Parse", Some("11111111")),
        located("a.rs", 2, TagKind::Function, "Render", None),
        located("a.rs", 3, TagKind::Function, "Load", Some("33333333")),
    ];
    assert!(check(&design(), &tags).is_empty());
    let states: Vec<LinkState> = function_states(&design(), &tags).into_iter().map(|s| s.2).collect();
    assert_eq!(states, [LinkState::Linked, LinkState::Linked, LinkState::Untracked]);
}

#[test]
fn the_design_leaves_out_the_entry_point() {
    let source = "variable A\nfunction main\n    > A\nfunction F A\n";
    let workspace = analyze_files("links-design", &[("root.tect", source)], "root.tect");
    let design = Design::from_structure(&workspace.structure);
    assert_eq!(design.functions.keys().collect::<Vec<_>>(), ["F"]);
    assert!(design.artifacts.contains("A"));
}

#[test]
fn accept_rewrites_outdated_tag_lines_and_nothing_else() {
    let dir = scratch("accept");
    let original = "fn a() {}\r\n// tect: function Render #deadbeef\r\nfn r() {}\n// tect: function Parse #11111111\nlast";
    let file = write(&dir, "a.rs", original);
    let untracked = write(&dir, "b.rs", "// tect: function Load\n");
    let tags = scan(std::slice::from_ref(&dir)).unwrap();
    let changes = outdated(&design(), &tags);
    assert_eq!(changes.len(), 1);
    assert_eq!((changes[0].name.as_str(), changes[0].line), ("Render", 2));
    apply(&changes).unwrap();
    assert_eq!(
        fs::read_to_string(&file).unwrap(),
        original.replace("#deadbeef", "#22222222")
    );
    assert_eq!(fs::read_to_string(&untracked).unwrap(), "// tect: function Load\n");
    assert!(outdated(&design(), &scan(&[dir]).unwrap()).is_empty());
}

#[test]
fn the_check_and_links_commands_parse() {
    use crate::{Cli, Commands};
    use clap::Parser;
    let cli = Cli::try_parse_from(["tect", "check", "d.tect", "--links", "src", "--links", "lib"]).unwrap();
    match cli.command {
        Some(Commands::Check { links, .. }) => assert_eq!(links, [PathBuf::from("src"), PathBuf::from("lib")]),
        _ => panic!("expected check"),
    }
    assert!(Cli::try_parse_from(["tect", "check", "d.tect", "--lsp", "rust-analyzer"]).is_err());
    assert!(Cli::try_parse_from(["tect", "check", "d.tect", "--links", "src", "--lsp-root", "."]).is_err());
    let cli = Cli::try_parse_from([
        "tect", "check", "d.tect", "--links", "src", "--lsp", "rust-analyzer", "--lsp-root", "crate",
    ])
    .unwrap();
    match cli.command {
        Some(Commands::Check { lsp, lsp_root, .. }) => {
            assert_eq!((lsp.as_deref(), lsp_root), (Some("rust-analyzer"), Some(PathBuf::from("crate"))));
        }
        _ => panic!("expected check"),
    }
    let cli = Cli::try_parse_from(["tect", "links", "d.tect", "src", "lib"]).unwrap();
    assert!(matches!(cli.command, Some(Commands::Links { accept: false, dry_run: false, .. })));
    let cli = Cli::try_parse_from(["tect", "links", "d.tect", "src", "--accept", "--dry-run"]).unwrap();
    match cli.command {
        Some(Commands::Links { accept: true, dry_run: true, args }) => {
            assert_eq!(args.dirs, [PathBuf::from("src")]);
        }
        _ => panic!("expected links --accept"),
    }
    assert!(Cli::try_parse_from(["tect", "links", "d.tect", "src", "--dry-run"]).is_err());
}
