//! # MADRE HAIL - Formatter regression test against the dsbg example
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
