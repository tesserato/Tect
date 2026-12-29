//! The `tect-gen-rust` executable: `describe` and `generate` over stdin and stdout.

use std::io::{self, Read};
use std::process::ExitCode;
use tect_plugin::GenerateRequest;

fn main() -> ExitCode {
    match std::env::args().nth(1).as_deref() {
        Some("describe") => print(&tect_gen_rust::describe()),
        Some("generate") => {
            let mut input = String::new();
            if let Err(error) = io::stdin().read_to_string(&mut input) {
                eprintln!("tect-gen-rust: cannot read stdin: {error}");
                return ExitCode::FAILURE;
            }
            match serde_json::from_str::<GenerateRequest>(&input) {
                Ok(request) => print(&tect_gen_rust::generate(&request)),
                Err(error) => {
                    eprintln!("tect-gen-rust: invalid request: {error}");
                    ExitCode::FAILURE
                }
            }
        }
        _ => {
            eprintln!("usage: tect-gen-rust describe | generate");
            ExitCode::from(2)
        }
    }
}

fn print<T: serde::Serialize>(value: &T) -> ExitCode {
    match serde_json::to_writer(io::stdout(), value) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("tect-gen-rust: cannot write the answer: {error}");
            ExitCode::FAILURE
        }
    }
}
