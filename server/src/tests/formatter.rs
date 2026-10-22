//! # MADRE HAIL - Formatter tests: the dsbg snapshot and line-ending preservation
use super::common::assert_output;
use crate::formatter::format_tect_source;
use std::fs::{self, File};
use std::io::Write;

#[test]
fn test_format_dsbg() {
    let input_path = "../examples/dsbg.tect";
    let content = fs::read_to_string(input_path).expect("Failed to read dsbg.tect");

    let formatted = format_tect_source(&content).expect("Failed to format content");
    // The directory is created by the engine test too, but tests run in any order.
    fs::create_dir_all("../examples/test_outputs").expect("Failed to create the output directory");
    let mut output = File::create("../examples/test_outputs/formatted_dsbg.tect")
        .expect("Failed to create ../examples/test_outputs/formatted_dsbg.tect");
    write!(output, "{}", formatted)
        .expect("Failed to write ../examples/test_outputs/formatted_dsbg.tect");

    assert_output(
        "../examples/expected_outputs/formatted_dsbg.tect",
        formatted,
    );
}

const SOURCE: &str = "# Docs\nvariable A\n\ngroup G\n\n# More\nG function F A\n    > A\nF\n";

#[test]
fn a_crlf_source_is_formatted_with_crlf_throughout() {
    let formatted =
        format_tect_source(&SOURCE.replace('\n', "\r\n")).expect("Failed to format content");
    assert!(formatted.contains('\n'));
    assert_eq!(
        formatted.matches('\n').count(),
        formatted.matches("\r\n").count(),
        "mixed line endings: {formatted:?}"
    );
}

#[test]
fn an_lf_source_is_formatted_without_carriage_returns() {
    let formatted = format_tect_source(SOURCE).expect("Failed to format content");
    assert!(
        !formatted.contains('\r'),
        "carriage return in: {formatted:?}"
    );
}
