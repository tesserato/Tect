//! Asks a language server whether tagged code is what the tag says it is.
//!
//! The server is started once, each file with tags is opened, and the symbols it reports
//! are matched with the tags (see [`symbols`](super::symbols)). A tag with no symbol after
//! it, or above a symbol of the wrong kind, is a finding.

use super::check::LinkFinding;
use super::rpc::RpcClient;
use super::scan::{read_source, FileTag};
use super::symbols::{flatten, verdict, Verdict};
use crate::models::DiagnosticCode;
use anyhow::{bail, Context, Result};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Duration;
use tower_lsp::lsp_types::{DocumentSymbolResponse, Url};

/// How long the server may take to answer a request. Servers index before they answer.
const TIMEOUT: Duration = Duration::from_secs(120);

/// How many times a request is repeated when the server says it was not ready.
const ATTEMPTS: usize = 5;

/// LSP error codes for "content modified" and "server cancelled": try again shortly.
const RETRY_LATER: [&str; 2] = ["-32801", "-32802"];

fn language_id(path: &Path) -> &'static str {
    match path.extension().and_then(|extension| extension.to_str()).unwrap_or("") {
        "rs" => "rust",
        "py" => "python",
        "go" => "go",
        "ts" | "tsx" => "typescript",
        "js" | "jsx" | "mjs" => "javascript",
        "java" => "java",
        "kt" => "kotlin",
        "cs" => "csharp",
        "c" | "h" => "c",
        "cc" | "cpp" | "hpp" => "cpp",
        "rb" => "ruby",
        "php" => "php",
        "swift" => "swift",
        "scala" => "scala",
        "lua" => "lua",
        _ => "plaintext",
    }
}

fn file_uri(path: &Path) -> Result<Url> {
    let absolute = std::fs::canonicalize(path).with_context(|| format!("Cannot open {}", path.display()))?;
    Url::from_file_path(&absolute).map_err(|_| anyhow::anyhow!("{} is not a valid file path", absolute.display()))
}

fn document_symbols(client: &mut RpcClient, uri: &Url) -> Result<DocumentSymbolResponse> {
    let params = json!({ "textDocument": { "uri": uri } });
    for attempt in 1..=ATTEMPTS {
        match client.request("textDocument/documentSymbol", params.clone()) {
            Ok(Value::Null) => return Ok(DocumentSymbolResponse::Nested(vec![])),
            Ok(answer) => return serde_json::from_value(answer).context("Unexpected documentSymbol answer"),
            Err(error) if attempt < ATTEMPTS && RETRY_LATER.iter().any(|code| error.to_string().contains(code)) => {
                std::thread::sleep(Duration::from_millis(500));
            }
            Err(error) => return Err(error),
        }
    }
    bail!("The language server never became ready")
}

/// Checks `tags` through an open connection. `root` is the workspace the server is started on.
pub fn verify_with(client: &mut RpcClient, root: &Path, tags: &[FileTag]) -> Result<Vec<LinkFinding>> {
    let root_uri = Url::from_directory_path(std::fs::canonicalize(root)?)
        .map_err(|_| anyhow::anyhow!("{} is not a valid directory", root.display()))?;
    client.request(
        "initialize",
        json!({
            "processId": std::process::id(),
            "rootUri": root_uri,
            "capabilities": { "textDocument": { "documentSymbol": { "hierarchicalDocumentSymbolSupport": true } } },
        }),
    )?;
    client.notify("initialized", json!({}))?;

    let mut by_file: BTreeMap<&PathBuf, Vec<&FileTag>> = BTreeMap::new();
    for tag in tags {
        by_file.entry(&tag.file).or_default().push(tag);
    }

    let mut findings = Vec::new();
    for (file, tags) in by_file {
        let Some(text) = read_source(file) else { continue };
        let uri = file_uri(file)?;
        client.notify(
            "textDocument/didOpen",
            json!({ "textDocument": { "uri": uri, "languageId": language_id(file), "version": 1, "text": text } }),
        )?;
        let symbols = flatten(document_symbols(client, &uri)?);
        client.notify("textDocument/didClose", json!({ "textDocument": { "uri": uri } }))?;

        let lines: Vec<&str> = text.lines().collect();
        for located in tags {
            let tag = &located.tag;
            let finding = match verdict(tag, &lines, &symbols) {
                Verdict::Fits(_) => continue,
                Verdict::NoSymbol => LinkFinding {
                    code: DiagnosticCode::LinkNoSymbol,
                    location: Some(located.location()),
                    message: format!("The tag for {} '{}' is not followed by a symbol.", tag.kind.as_str(), tag.name),
                    help: "Put the tag directly above the function, type or module it describes.".into(),
                },
                Verdict::WrongKind(symbol) => LinkFinding {
                    code: DiagnosticCode::LinkWrongKind,
                    location: Some(located.location()),
                    message: format!(
                        "The tag says {} '{}', but the symbol below it, '{}', has kind {}.",
                        tag.kind.as_str(),
                        tag.name,
                        symbol.name,
                        symbol_kind_name(&symbol)
                    ),
                    help: "Move the tag to the right symbol, or change its kind.".into(),
                },
            };
            findings.push(finding);
        }
    }
    Ok(findings)
}

fn symbol_kind_name(symbol: &super::symbols::Symbol) -> String {
    format!("{:?}", symbol.kind).to_lowercase()
}

/// Starts `command` as a language server and checks `tags` with it.
pub fn verify(command: &str, root: &Path, tags: &[FileTag]) -> Result<Vec<LinkFinding>> {
    let mut words = command.split_whitespace();
    let program = words.next().context("The language server command is empty")?;
    let mut child = Command::new(program)
        .args(words)
        .current_dir(root)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .with_context(|| format!("Failed to start the language server `{command}`"))?;
    let stdin = child.stdin.take().context("The language server has no stdin")?;
    let stdout = child.stdout.take().context("The language server has no stdout")?;
    let mut client = RpcClient::new(stdout, stdin, TIMEOUT);

    let result = verify_with(&mut client, root, tags);

    // Ask politely, then make sure it is gone.
    let _ = client.request("shutdown", Value::Null);
    let _ = client.notify("exit", Value::Null);
    drop(client);
    let _ = child.kill();
    let _ = child.wait();
    result
}
