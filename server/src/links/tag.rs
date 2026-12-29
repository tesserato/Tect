//! The link tag: a comment line that names the Tect symbol the code below implements.
//!
//! ```text
//! // tect: function Parse #3fa91c20
//! # tect: artifact Page
//! -- tect: group Parsing
//! ```
//!
//! The comment leader is whatever the language uses (up to four punctuation characters), so
//! the same reader serves every language.

use regex::Regex;
use std::sync::OnceLock;

/// What a tag points at in the design.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum TagKind {
    Function,
    Artifact,
    Group,
}

impl TagKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Function => "function",
            Self::Artifact => "artifact",
            Self::Group => "group",
        }
    }

    fn parse(word: &str) -> Option<Self> {
        match word {
            "function" => Some(Self::Function),
            "artifact" => Some(Self::Artifact),
            "group" => Some(Self::Group),
            _ => None,
        }
    }
}

/// One parsed tag line.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Tag {
    pub kind: TagKind,
    /// The name in the design.
    pub name: String,
    /// The contract fingerprint recorded when the tag was written, if any.
    pub fingerprint: Option<String>,
    /// One-based line number in the file.
    pub line: usize,
}

fn tag_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    PATTERN.get_or_init(|| {
        Regex::new(
            r"^\s*[^\w\s]{0,4}\s*tect:\s*(function|artifact|group)\s+([A-Za-z][A-Za-z0-9_]*)(?:\s+#([0-9a-f]{8})\b)?",
        )
        .expect("the tag pattern is valid")
    })
}

/// Reads one line as a tag, `None` when it is not one. `line` is the one-based position.
pub fn parse_line(text: &str, line: usize) -> Option<Tag> {
    let captures = tag_pattern().captures(text)?;
    Some(Tag {
        kind: TagKind::parse(&captures[1])?,
        name: captures[2].to_string(),
        fingerprint: captures.get(3).map(|m| m.as_str().to_string()),
        line,
    })
}

/// Every tag in `text`, in order.
pub fn parse_text(text: &str) -> Vec<Tag> {
    text.lines()
        .enumerate()
        .filter_map(|(index, line)| parse_line(line, index + 1))
        .collect()
}

/// Rewrites the fingerprint of the tag on `line`, keeping everything else on the line.
/// `None` when the line is not a tag.
pub fn restamp(line: &str, fingerprint: &str) -> Option<String> {
    let captures = tag_pattern().captures(line)?;
    let name_end = captures.get(2)?.end();
    let rest_start = captures.get(3).map_or(name_end, |old| old.end());
    Some(format!("{} #{fingerprint}{}", &line[..name_end], &line[rest_start..]))
}
