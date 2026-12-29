//! The whole link workflow through the real executables: generate with the Rust plugin,
//! compile the result, edit the code and the design, and watch the link checks follow.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const DESIGN: &str = "\
variable Page
variable Doc
error BadPage
group Parsing

function main
    > [Page]

# Turns a page into a document.
Parsing function Parse Page
    > Doc
    | BadPage

function Show Doc

function Recover BadPage
";

fn tect() -> Command {
    Command::new(env!("CARGO_BIN_EXE_tect"))
}

/// Builds the Rust plugin and returns its path, next to the `tect` executable.
fn plugin() -> PathBuf {
    let status = Command::new(std::env::var("CARGO").unwrap_or_else(|_| "cargo".into()))
        .args(["build", "--quiet", "--package", "tect-gen-rust"])
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .status()
        .expect("cargo runs");
    assert!(status.success(), "the plugin builds");
    let tect = PathBuf::from(env!("CARGO_BIN_EXE_tect"));
    let name = format!("tect-gen-rust{}", std::env::consts::EXE_SUFFIX);
    let path = tect.with_file_name(name);
    assert!(path.is_file(), "{} exists", path.display());
    path
}

fn text(output: &Output) -> String {
    format!("{}{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr))
}

fn run(command: &mut Command) -> (bool, String) {
    let output = command.output().expect("the command runs");
    (output.status.success(), text(&output))
}

fn scratch(label: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("tect-e2e-{label}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn generate(design: &Path, plugin: &Path, out: &Path) -> (bool, String) {
    run(tect().arg("gen").arg(design).args(["--lang", "rust", "-o"]).arg(out).arg("--plugin").arg(plugin))
}

fn check_links(design: &Path, src: &Path) -> (bool, String) {
    run(tect().arg("check").arg(design).arg("--links").arg(src).arg("--deny-warnings"))
}

#[test]
fn generate_compile_edit_and_follow_the_design() {
    let dir = scratch("workflow");
    let design = dir.join("design.tect");
    let out = dir.join("crate");
    fs::write(&design, DESIGN).unwrap();
    let plugin = plugin();

    // First run creates every file, and the result compiles.
    let (ok, report) = generate(&design, &plugin, &out);
    assert!(ok, "{report}");
    for file in ["src/lib.rs", "src/types.rs", "src/functions.rs", "src/parsing/mod.rs"] {
        assert!(report.contains(file) && out.join(file).is_file(), "{file}: {report}");
    }
    fs::write(out.join("Cargo.toml"), "[package]\nname = \"generated\"\nversion = \"0.1.0\"\nedition = \"2021\"\n").unwrap();
    let (ok, report) = run(
        Command::new(std::env::var("CARGO").unwrap_or_else(|_| "cargo".into()))
            .args(["check", "--quiet"])
            .current_dir(&out)
            .env("CARGO_TARGET_DIR", dir.join("target")),
    );
    assert!(ok, "the generated crate compiles:\n{report}");

    // Every function is linked, so the link check is clean.
    let (ok, report) = check_links(&design, &out.join("src"));
    assert!(ok, "{report}");

    // A second run changes nothing.
    let (ok, report) = generate(&design, &plugin, &out);
    assert!(ok && !report.contains("created") && !report.contains("updated"), "{report}");

    // Code written by hand survives another run.
    let parsing = out.join("src/parsing/mod.rs");
    let edited = fs::read_to_string(&parsing).unwrap().replace("todo!()", "unimplemented!(\"mine\")");
    fs::write(&parsing, &edited).unwrap();
    let (ok, _) = generate(&design, &plugin, &out);
    assert!(ok);
    assert_eq!(fs::read_to_string(&parsing).unwrap(), edited);

    // A changed contract is flagged in the code, and accepting records it.
    fs::write(&design, DESIGN.replace("Parse Page", "Parse [Page]")).unwrap();
    let (ok, report) = check_links(&design, &out.join("src"));
    assert!(!ok && report.contains("link-outdated") && report.contains("'Parse'"), "{report}");
    let (ok, report) = run(tect().arg("links").arg(&design).arg(out.join("src")).arg("--accept"));
    assert!(ok, "{report}");
    let (ok, report) = check_links(&design, &out.join("src"));
    assert!(ok, "{report}");
    assert!(fs::read_to_string(&parsing).unwrap().contains("unimplemented!(\"mine\")"), "accept leaves code alone");

    // A function that leaves the design leaves an orphan tag behind.
    fs::write(&design, DESIGN.replace("function Show Doc\n", "")).unwrap();
    let (ok, report) = check_links(&design, &out.join("src"));
    assert!(!ok && report.contains("link-orphan") && report.contains("'Show'"), "{report}");
}

#[test]
fn gen_explains_what_is_wrong() {
    let dir = scratch("errors");
    let design = dir.join("design.tect");
    fs::write(&design, DESIGN).unwrap();

    let (ok, report) = run(tect().arg("gen").arg(&design).args(["--lang", "no-such-language", "-o"]).arg(dir.join("out")));
    assert!(!ok && report.contains("tect-gen-no-such-language") && report.contains("--plugin"), "{report}");

    fs::write(&design, "function F Missing\n").unwrap();
    let (ok, report) = run(tect().arg("gen").arg(&design).args(["--lang", "rust", "-o"]).arg(dir.join("out")));
    assert!(!ok, "{report}");
}
