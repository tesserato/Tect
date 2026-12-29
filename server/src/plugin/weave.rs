//! Places generated units into a file without touching what is there.
//!
//! Each unit goes under its link tag. A unit already tagged in the file is kept byte for
//! byte, one that is missing is appended, and nothing is ever deleted or rewritten. A kept
//! function whose tag records an older contract is reported as outdated, and left alone.

use crate::links::check::Design;
use crate::links::tag::{parse_text, Tag, TagKind};
use std::collections::BTreeSet;
use tect_plugin::{FilePlan, Unit, UnitKind};

/// A symbol, for reports.
pub type Symbol = (TagKind, String);

/// The result of placing one file's units.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Woven {
    /// The whole file after the change.
    pub text: String,
    /// The file did not exist.
    pub created: bool,
    pub added: Vec<Symbol>,
    pub kept: Vec<Symbol>,
    /// Kept units whose tag records an older contract than the design's.
    pub outdated: Vec<Symbol>,
}

impl Woven {
    /// Whether the file needs writing.
    pub fn changed(&self, existing: Option<&str>) -> bool {
        existing != Some(self.text.as_str())
    }
}

fn tag_kind(kind: UnitKind) -> TagKind {
    match kind {
        UnitKind::Function => TagKind::Function,
        UnitKind::Artifact => TagKind::Artifact,
        UnitKind::Group => TagKind::Group,
    }
}

/// The tag line of a symbol, with the contract fingerprint of a function.
pub fn tag_line(comment_prefix: &str, kind: TagKind, name: &str, design: &Design) -> String {
    let fingerprint = (kind == TagKind::Function).then(|| design.functions.get(name)).flatten();
    match fingerprint {
        Some(fingerprint) => format!("{comment_prefix} tect: {} {name} #{fingerprint}", kind.as_str()),
        None => format!("{comment_prefix} tect: {} {name}", kind.as_str()),
    }
}

fn block(comment_prefix: &str, unit: &Unit, design: &Design, eol: &str) -> String {
    let mut lines = vec![tag_line(comment_prefix, tag_kind(unit.kind), &unit.name, design)];
    lines.extend(unit.text.trim_end().lines().map(str::to_string));
    lines.join(eol) + eol
}

fn existing_tag<'a>(tags: &'a [Tag], kind: TagKind, name: &str) -> Option<&'a Tag> {
    tags.iter().find(|tag| tag.kind == kind && tag.name == name)
}

/// Places `file`'s units into `existing` (`None` when the file does not exist yet).
pub fn weave(existing: Option<&str>, file: &FilePlan, comment_prefix: &str, design: &Design) -> Woven {
    let eol = if existing.is_some_and(|text| text.contains("\r\n")) { "\r\n" } else { "\n" };
    let tags = existing.map(parse_text).unwrap_or_default();

    let (mut added, mut kept, mut outdated) = (Vec::new(), Vec::new(), Vec::new());
    let mut seen = BTreeSet::new();
    let mut blocks = Vec::new();
    for unit in &file.units {
        let kind = tag_kind(unit.kind);
        let symbol = (kind, unit.name.clone());
        if !seen.insert(symbol.clone()) {
            continue;
        }
        match existing_tag(&tags, kind, &unit.name) {
            Some(tag) => {
                let current = design.functions.get(&unit.name);
                if kind == TagKind::Function
                    && tag.fingerprint.as_ref().is_some_and(|recorded| Some(recorded) != current)
                {
                    outdated.push(symbol.clone());
                }
                kept.push(symbol);
            }
            None => {
                blocks.push(block(comment_prefix, unit, design, eol));
                added.push(symbol);
            }
        }
    }

    let created = existing.is_none();
    let mut text = existing.unwrap_or_default().to_string();
    if created {
        if let Some(header) = file.header.as_deref().filter(|header| !header.trim().is_empty()) {
            let lines: Vec<&str> = header.trim_end().lines().collect();
            text = lines.join(eol) + eol;
            if !blocks.is_empty() {
                text += eol;
            }
        }
    } else if !blocks.is_empty() {
        if !text.is_empty() && !text.ends_with('\n') {
            text += eol;
        }
        if !text.is_empty() {
            text += eol;
        }
    }
    text += &blocks.join(eol);

    Woven { text, created, added, kept, outdated }
}
