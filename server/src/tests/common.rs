//! # MADRE HAIL - Test helpers: expected-output comparison and multi-file analysis
use crate::analyzer::Workspace;
use std::fs;
use std::path::Path;
use tower_lsp::lsp_types::{DiagnosticSeverity, Url};

pub fn assert_output(path_str: &str, actual: String) {
    let path = Path::new(path_str);

    // Normalize newlines in actual content to ensure consistent comparison
    let actual_normalized = actual.replace("\r\n", "\n");

    if std::env::var("UPDATE_EXPECTED").is_ok() {
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).expect("Failed to create expected output directory");
        }
        // Write the normalized version? Or raw?
        // usually best to write consistent \n, git handles conversion.
        fs::write(path, &actual_normalized).expect("Unable to write expected output");
        println!("Updated expected output: {}", path_str);
        return;
    }

    let expected = fs::read_to_string(path).unwrap_or_else(|_| {
        panic!(
            "Expected output file not found at: {}\nRun with UPDATE_EXPECTED=1 to create it.",
            path_str
        )
    });

    let expected_normalized = expected.replace("\r\n", "\n");

    if expected_normalized != actual_normalized {
        // Print a diff-like message or just the mismatch
        // Using assert_eq! gives a decent diff in typical test runners
        assert_eq!(
            expected_normalized, actual_normalized,
            "Output mismatch for file: {}. Run UPDATE_EXPECTED=1 to update.",
            path_str
        );
    }
}

/// Writes `files` (name, content) into a fresh directory and analyzes `root` from there.
///
/// A real directory rather than in-memory content, because imports are resolved against the
/// file system.
pub fn analyze_files(label: &str, files: &[(&str, &str)], root: &str) -> Workspace {
    let dir = std::env::temp_dir().join(format!("tect-tests-{}-{}", label, std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("Failed to create the test directory");
    for (name, content) in files {
        fs::write(dir.join(name), content).expect("Failed to write a test source");
    }
    let root_path = fs::canonicalize(dir.join(root)).expect("The root source does not exist");
    let mut workspace = Workspace::new();
    workspace.analyze(Url::from_file_path(root_path).unwrap(), None);
    workspace
}

/// The messages of every diagnostic of `severity`, in the order they were reported.
pub fn messages(workspace: &Workspace, severity: DiagnosticSeverity) -> Vec<String> {
    workspace
        .structure
        .diagnostics
        .iter()
        .filter(|d| d.severity == severity)
        .map(|d| d.message.clone())
        .collect()
}
