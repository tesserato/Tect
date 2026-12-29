//! Compares the design with the tags found in the code.

use super::contract::fingerprint;
use super::scan::FileTag;
use super::tag::TagKind;
use crate::models::{DiagnosticCode, ProgramStructure};
use std::collections::{BTreeMap, BTreeSet};

/// What the design offers to be linked, reduced to names and contract fingerprints.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct Design {
    /// Function name to contract fingerprint. The entry point is not in it: it has no code.
    pub functions: BTreeMap<String, String>,
    pub artifacts: BTreeSet<String>,
    pub groups: BTreeSet<String>,
}

impl Design {
    pub fn from_structure(structure: &ProgramStructure) -> Self {
        Self {
            functions: structure
                .catalog
                .iter()
                .filter(|(name, _)| structure.entrypoint.as_ref() != Some(*name))
                .map(|(name, function)| (name.clone(), fingerprint(function)))
                .collect(),
            artifacts: structure.artifacts.keys().cloned().collect(),
            groups: structure.groups.keys().cloned().collect(),
        }
    }

    fn defines(&self, kind: TagKind, name: &str) -> bool {
        match kind {
            TagKind::Function => self.functions.contains_key(name),
            TagKind::Artifact => self.artifacts.contains(name),
            TagKind::Group => self.groups.contains(name),
        }
    }
}

/// A mismatch between the design and the code.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LinkFinding {
    pub code: DiagnosticCode,
    /// `path:line` of the tag, when the finding is about one.
    pub location: Option<String>,
    pub message: String,
    pub help: String,
}

/// How the code stands towards one function of the design.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LinkState {
    /// Tagged, and the recorded contract is the current one.
    Linked,
    /// Tagged without a fingerprint, so contract changes go unnoticed.
    Untracked,
    /// Tagged against an older contract.
    Outdated,
    /// No tag.
    Unmapped,
}

impl LinkState {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Linked => "linked",
            Self::Untracked => "linked, no fingerprint",
            Self::Outdated => "outdated",
            Self::Unmapped => "unmapped",
        }
    }
}

/// Each function of the design with its first tag and state, by name.
pub fn function_states<'a>(design: &Design, tags: &'a [FileTag]) -> Vec<(String, Option<&'a FileTag>, LinkState)> {
    design
        .functions
        .iter()
        .map(|(name, current)| {
            let tag = tags.iter().find(|t| t.tag.kind == TagKind::Function && &t.tag.name == name);
            let state = match tag.map(|t| &t.tag.fingerprint) {
                None => LinkState::Unmapped,
                Some(None) => LinkState::Untracked,
                Some(Some(recorded)) if recorded == current => LinkState::Linked,
                Some(Some(_)) => LinkState::Outdated,
            };
            (name.clone(), tag, state)
        })
        .collect()
}

/// All findings, tags first (in file order), then functions without a tag by name.
pub fn check(design: &Design, tags: &[FileTag]) -> Vec<LinkFinding> {
    let mut findings = Vec::new();
    let mut first_seen: BTreeMap<(TagKind, &str), &FileTag> = BTreeMap::new();

    for located in tags {
        let (kind, name) = (located.tag.kind, located.tag.name.as_str());
        if !design.defines(kind, name) {
            findings.push(LinkFinding {
                code: DiagnosticCode::LinkOrphan,
                location: Some(located.location()),
                message: format!("The tag names {} '{name}', which the design does not define.", kind.as_str()),
                help: "Rename the tag to the current name, or remove it if the symbol left the design.".into(),
            });
            continue;
        }
        if let Some(first) = first_seen.get(&(kind, name)) {
            findings.push(LinkFinding {
                code: DiagnosticCode::LinkDuplicate,
                location: Some(located.location()),
                message: format!(
                    "{} '{name}' is tagged more than once; the first tag is at {}.",
                    capitalize(kind.as_str()),
                    first.location()
                ),
                help: "Keep one tag per symbol, on the code that implements it.".into(),
            });
            continue;
        }
        first_seen.insert((kind, name), located);
        if let (TagKind::Function, Some(recorded)) = (kind, &located.tag.fingerprint) {
            if design.functions.get(name).is_some_and(|current| current != recorded) {
                findings.push(LinkFinding {
                    code: DiagnosticCode::LinkOutdated,
                    location: Some(located.location()),
                    message: format!("The contract of '{name}' changed after this tag was written."),
                    help: "Review the code against the new contract, then run `tect links --accept` to record it.".into(),
                });
            }
        }
    }

    for name in design.functions.keys() {
        if !first_seen.contains_key(&(TagKind::Function, name.as_str())) {
            findings.push(LinkFinding {
                code: DiagnosticCode::LinkUnmapped,
                location: None,
                message: format!("Function '{name}' has no tag in the code."),
                help: format!("Add `tect: function {name}` in a comment above its implementation."),
            });
        }
    }
    findings
}

fn capitalize(word: &str) -> String {
    let mut chars = word.chars();
    chars.next().map(|first| first.to_uppercase().chain(chars).collect()).unwrap_or_default()
}
