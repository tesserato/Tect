//! Matches tags with the symbols a language server reports.
//!
//! Pure: the server's answer goes in, a verdict per tag comes out.

use super::tag::{Tag, TagKind};
use tower_lsp::lsp_types::{DocumentSymbol, DocumentSymbolResponse, SymbolKind};

/// A symbol and the lines (zero-based, inclusive) its range covers. Servers differ in whether
/// the range includes the comments above the item.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Symbol {
    pub name: String,
    pub kind: SymbolKind,
    pub line: usize,
    pub end_line: usize,
}

fn collect(symbols: &[DocumentSymbol], out: &mut Vec<Symbol>) {
    for symbol in symbols {
        out.push(Symbol {
            name: symbol.name.clone(),
            kind: symbol.kind,
            line: symbol.range.start.line as usize,
            end_line: symbol.range.end.line as usize,
        });
        collect(symbol.children.as_deref().unwrap_or_default(), out);
    }
}

/// Every symbol of the answer, nested ones included, in order of position.
pub fn flatten(response: DocumentSymbolResponse) -> Vec<Symbol> {
    let mut symbols = Vec::new();
    match response {
        DocumentSymbolResponse::Nested(nested) => collect(&nested, &mut symbols),
        #[allow(deprecated)]
        DocumentSymbolResponse::Flat(flat) => symbols.extend(flat.into_iter().map(|symbol| Symbol {
            name: symbol.name,
            kind: symbol.kind,
            line: symbol.location.range.start.line as usize,
            end_line: symbol.location.range.end.line as usize,
        })),
    }
    symbols.sort_by_key(|symbol| symbol.line);
    symbols
}

/// What the kinds of symbols may be for each kind of tag.
fn fits(tag: TagKind, symbol: SymbolKind) -> bool {
    match tag {
        TagKind::Function => [SymbolKind::FUNCTION, SymbolKind::METHOD, SymbolKind::CONSTRUCTOR].contains(&symbol),
        TagKind::Artifact => [
            SymbolKind::CLASS,
            SymbolKind::STRUCT,
            SymbolKind::ENUM,
            SymbolKind::INTERFACE,
            SymbolKind::CONSTANT,
            SymbolKind::VARIABLE,
            SymbolKind::OBJECT,
            SymbolKind::TYPE_PARAMETER,
        ]
        .contains(&symbol),
        TagKind::Group => [SymbolKind::MODULE, SymbolKind::NAMESPACE, SymbolKind::PACKAGE].contains(&symbol),
    }
}

/// The verdict for one tag.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verdict {
    Fits(Symbol),
    NoSymbol,
    WrongKind(Symbol),
}

/// Blank lines, comments, attributes and decorators may sit between a tag and its symbol.
fn is_decoration(line: &str) -> bool {
    let line = line.trim_start();
    line.is_empty() || line.starts_with(['/', '#', '@', '[', '*', '-', ';'])
}

fn judge(tag: &Tag, symbol: &Symbol) -> Verdict {
    if fits(tag.kind, symbol.kind) {
        Verdict::Fits(symbol.clone())
    } else {
        Verdict::WrongKind(symbol.clone())
    }
}

/// The symbol the tag is about: the first one that starts on the tag's line or below it,
/// looking past decoration only. Failing that, one whose range starts in the block of
/// comments right above the tag and still covers it (some servers include leading comments).
pub fn verdict(tag: &Tag, lines: &[&str], symbols: &[Symbol]) -> Verdict {
    let tag_line = tag.line - 1;
    for (line, text) in lines.iter().enumerate().skip(tag_line) {
        if let Some(symbol) = symbols.iter().find(|symbol| symbol.line == line) {
            return judge(tag, symbol);
        }
        if line > tag_line && !is_decoration(text) {
            break;
        }
    }
    symbols
        .iter()
        .filter(|symbol| symbol.line < tag_line && symbol.end_line >= tag_line)
        .filter(|symbol| lines[symbol.line..tag_line].iter().all(|line| is_decoration(line)))
        .max_by_key(|symbol| symbol.line)
        .map_or(Verdict::NoSymbol, |symbol| judge(tag, symbol))
}
