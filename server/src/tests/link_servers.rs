//! The language server check: JSON-RPC framing, matching tags with symbols, and a whole
//! session against a fake server running in a thread.

use crate::links::lsp::verify_with;
use crate::links::rpc::{read_message, write_message, RpcClient};
use crate::links::scan::FileTag;
use crate::links::symbols::{verdict, Symbol, Verdict};
use crate::links::tag::{parse_text, Tag, TagKind};
use crate::models::DiagnosticCode;
use serde_json::{json, Value};
use std::fs;
use std::io::{pipe, BufReader};
use std::thread;
use std::time::Duration;
use tower_lsp::lsp_types::SymbolKind;

/// A client wired to `serve`, which plays the server: it gets each request and returns
/// the result, or `None` to stay silent. It may use the writer to send more first.
fn client_with_server(
    timeout: Duration,
    mut serve: impl FnMut(&str, &Value, &mut dyn FnMut(Value)) -> Option<Value> + Send + 'static,
) -> RpcClient {
    let (client_reads, server_writes) = pipe().unwrap();
    let (server_reads, client_writes) = pipe().unwrap();
    thread::spawn(move || {
        let mut reader = BufReader::new(server_reads);
        let mut writer = server_writes;
        while let Ok(Some(message)) = read_message(&mut reader) {
            let Some(method) = message["method"].as_str().map(str::to_string) else { continue };
            let Some(id) = message.get("id").cloned() else {
                serve(&method, &message["params"], &mut |_| {});
                continue;
            };
            let mut send = |value: Value| write_message(&mut writer, &value).unwrap();
            if let Some(result) = serve(&method, &message["params"], &mut send) {
                if let Some(error) = result.get("__error") {
                    write_message(&mut writer, &json!({ "jsonrpc": "2.0", "id": id, "error": { "code": -32000, "message": error } })).unwrap();
                } else {
                    write_message(&mut writer, &json!({ "jsonrpc": "2.0", "id": id, "result": result })).unwrap();
                }
            }
        }
    });
    RpcClient::new(client_reads, client_writes, timeout)
}

const SECOND: Duration = Duration::from_secs(5);

#[test]
fn requests_get_their_answers_and_errors_are_reported() {
    let mut client = client_with_server(SECOND, |method, params, _| match method {
        "echo" => Some(params.clone()),
        "fail" => Some(json!({ "__error": "it broke" })),
        _ => None,
    });
    assert_eq!(client.request("echo", json!({ "a": 1 })).unwrap(), json!({ "a": 1 }));
    assert_eq!(client.request("echo", json!([1, 2])).unwrap(), json!([1, 2]));
    let message = client.request("fail", Value::Null).unwrap_err().to_string();
    assert!(message.contains("it broke") && message.contains("fail"), "{message}");
}

#[test]
fn the_client_answers_the_server_while_it_waits() {
    let (answers, seen) = std::sync::mpsc::channel();
    let mut client = client_with_server(SECOND, move |method, _, send| {
        if method != "work" {
            // The answer to our requests: arrives as a message without a method.
            return None;
        }
        send(json!({ "jsonrpc": "2.0", "method": "window/logMessage", "params": { "message": "busy" } }));
        send(json!({ "jsonrpc": "2.0", "id": 900, "method": "workspace/configuration", "params": { "items": [{}, {}] } }));
        send(json!({ "jsonrpc": "2.0", "id": 901, "method": "client/registerCapability", "params": {} }));
        let _ = answers.send(());
        Some(json!("done"))
    });
    assert_eq!(client.request("work", Value::Null).unwrap(), json!("done"));
    seen.recv().unwrap();
}

#[test]
fn a_silent_or_closed_server_is_an_error_not_a_hang() {
    let mut silent = client_with_server(Duration::from_millis(150), |_, _, _| None);
    let message = silent.request("anything", Value::Null).unwrap_err().to_string();
    assert!(message.contains("no answer"), "{message}");

    let (client_reads, server_writes) = pipe().unwrap();
    let (_server_reads, client_writes) = pipe().unwrap();
    drop(server_writes);
    let mut closed = RpcClient::new(client_reads, client_writes, SECOND);
    let message = closed.request("anything", Value::Null).unwrap_err().to_string();
    assert!(message.contains("closed"), "{message}");
}

// --- matching tags with symbols ---

fn symbol(name: &str, kind: SymbolKind, line: usize, end_line: usize) -> Symbol {
    Symbol { name: name.into(), kind, line, end_line }
}

fn tag_in(source: &str) -> (Tag, Vec<&str>) {
    (parse_text(source).remove(0), source.lines().collect())
}

#[test]
fn a_tag_belongs_to_the_symbol_below_it() {
    let source = "// tect: function Parse\n\n/// docs\n#[inline]\npub fn parse() {}\n";
    let (tag, lines) = tag_in(source);
    // A server whose range starts at the item (pyright style) and one that includes the
    // comment above it (rust-analyzer style) give the same verdict.
    for start in [4, 0] {
        let symbols = [symbol("parse", SymbolKind::FUNCTION, start, 4)];
        assert!(matches!(verdict(&tag, &lines, &symbols), Verdict::Fits(s) if s.name == "parse"), "start {start}");
    }
}

#[test]
fn comments_above_the_tag_do_not_hide_the_symbol() {
    let source = "// an ordinary comment\n// tect: function Parse\nfn parse() {}\n";
    let (tag, lines) = tag_in(source);
    let symbols = [symbol("parse", SymbolKind::FUNCTION, 0, 2)];
    assert!(matches!(verdict(&tag, &lines, &symbols), Verdict::Fits(_)));
}

#[test]
fn a_tag_inside_a_container_is_about_the_item_not_the_container() {
    let source = "impl Parser {\n    // tect: function Parse\n    fn parse() {}\n    fn other() {}\n}\n";
    let (tag, lines) = tag_in(source);
    let symbols = [
        symbol("Parser", SymbolKind::OBJECT, 0, 4),
        symbol("parse", SymbolKind::METHOD, 1, 2),
        symbol("other", SymbolKind::METHOD, 3, 3),
    ];
    assert!(matches!(verdict(&tag, &lines, &symbols), Verdict::Fits(s) if s.name == "parse"));
    // A server that leaves the comment out of the range gives the same answer.
    let symbols = [
        symbol("Parser", SymbolKind::OBJECT, 0, 4),
        symbol("parse", SymbolKind::METHOD, 2, 2),
        symbol("other", SymbolKind::METHOD, 3, 3),
    ];
    assert!(matches!(verdict(&tag, &lines, &symbols), Verdict::Fits(s) if s.name == "parse"));
}

#[test]
fn wrong_kinds_and_missing_symbols_are_told_apart() {
    let (tag, lines) = tag_in("// tect: function Parse\nstruct Parse;\n");
    let symbols = [symbol("Parse", SymbolKind::STRUCT, 1, 1)];
    assert!(matches!(verdict(&tag, &lines, &symbols), Verdict::WrongKind(s) if s.name == "Parse"));

    let (tag, lines) = tag_in("// tect: function Parse\nlet x = 1;\nfn later() {}\n");
    let symbols = [symbol("later", SymbolKind::FUNCTION, 2, 2)];
    assert_eq!(verdict(&tag, &lines, &symbols), Verdict::NoSymbol, "code in between ends the search");

    let (tag, lines) = tag_in("fn a() {}\n// tect: function Parse\n");
    assert_eq!(verdict(&tag, &lines, &[symbol("a", SymbolKind::FUNCTION, 0, 0)]), Verdict::NoSymbol);

    for (kind, symbol_kind, fits) in [
        (TagKind::Artifact, SymbolKind::STRUCT, true),
        (TagKind::Artifact, SymbolKind::CLASS, true),
        (TagKind::Artifact, SymbolKind::FUNCTION, false),
        (TagKind::Group, SymbolKind::MODULE, true),
        (TagKind::Group, SymbolKind::NAMESPACE, true),
        (TagKind::Group, SymbolKind::STRUCT, false),
        (TagKind::Function, SymbolKind::CONSTRUCTOR, true),
    ] {
        let tag = Tag { kind, name: "X".into(), fingerprint: None, line: 1 };
        let outcome = verdict(&tag, &["// tect", "item"], &[symbol("x", symbol_kind, 1, 1)]);
        assert_eq!(matches!(outcome, Verdict::Fits(_)), fits, "{kind:?} over {symbol_kind:?}");
    }
}

// --- a whole session ---

#[test]
fn a_session_reports_tags_the_server_does_not_back() {
    let dir = std::env::temp_dir().join(format!("tect-lsp-session-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    let file = dir.join("a.rs");
    fs::write(
        &file,
        "// tect: function Fine\nfn fine() {}\n\n// tect: function Mistyped\nstruct Mistyped;\n\n// tect: function Dangling\n",
    )
    .unwrap();
    let tags: Vec<FileTag> = parse_text(&fs::read_to_string(&file).unwrap())
        .into_iter()
        .map(|tag| FileTag { file: file.clone(), tag })
        .collect();
    assert_eq!(tags.len(), 3);

    let mut calls = Vec::new();
    let (record, recorded) = std::sync::mpsc::channel();
    let mut client = client_with_server(SECOND, move |method, params, _| {
        let _ = record.send(method.to_string());
        match method {
            "initialize" => {
                assert!(params["rootUri"].as_str().unwrap().starts_with("file:///"));
                Some(json!({ "capabilities": {} }))
            }
            "textDocument/documentSymbol" => Some(json!([
                { "name": "fine", "kind": 12, "range": { "start": { "line": 1, "character": 0 }, "end": { "line": 1, "character": 11 } },
                  "selectionRange": { "start": { "line": 1, "character": 3 }, "end": { "line": 1, "character": 7 } } },
                { "name": "Mistyped", "kind": 23, "range": { "start": { "line": 4, "character": 0 }, "end": { "line": 4, "character": 16 } },
                  "selectionRange": { "start": { "line": 4, "character": 7 }, "end": { "line": 4, "character": 15 } } },
            ])),
            _ => None,
        }
    });

    let findings = verify_with(&mut client, &dir, &tags).unwrap();
    drop(client);
    while let Ok(method) = recorded.try_recv() {
        calls.push(method);
    }
    let codes: Vec<(DiagnosticCode, String)> =
        findings.iter().map(|f| (f.code, f.location.clone().unwrap())).collect();
    assert_eq!(
        codes,
        [
            (DiagnosticCode::LinkWrongKind, format!("{}:4", file.display())),
            (DiagnosticCode::LinkNoSymbol, format!("{}:7", file.display())),
        ]
    );
    assert!(findings[0].message.contains("'Mistyped'") && findings[0].message.contains("struct"), "{}", findings[0].message);
    assert_eq!(calls.iter().filter(|c| *c == "initialize").count(), 1);
    assert!(calls.contains(&"textDocument/documentSymbol".to_string()));
    assert!(calls.contains(&"textDocument/didOpen".to_string()), "{calls:?}");
}
