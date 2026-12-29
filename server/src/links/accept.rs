//! Records the current contract in the tags of code that was reviewed.

use super::check::Design;
use super::scan::{read_source, FileTag};
use super::tag::{restamp, TagKind};
use anyhow::{Context, Result};
use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

/// One tag line to rewrite.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Restamp {
    pub file: PathBuf,
    pub line: usize,
    pub name: String,
    pub fingerprint: String,
}

/// The tags whose recorded fingerprint differs from the design's current one.
pub fn outdated(design: &Design, tags: &[FileTag]) -> Vec<Restamp> {
    tags.iter()
        .filter(|located| located.tag.kind == TagKind::Function)
        .filter_map(|located| {
            let recorded = located.tag.fingerprint.as_ref()?;
            let current = design.functions.get(&located.tag.name)?;
            (recorded != current).then(|| Restamp {
                file: located.file.clone(),
                line: located.tag.line,
                name: located.tag.name.clone(),
                fingerprint: current.clone(),
            })
        })
        .collect()
}

/// Rewrites the tag lines of `changes`, and only those lines. Line endings are kept.
pub fn apply(changes: &[Restamp]) -> Result<()> {
    let mut by_file: BTreeMap<&PathBuf, Vec<&Restamp>> = BTreeMap::new();
    for change in changes {
        by_file.entry(&change.file).or_default().push(change);
    }
    for (file, changes) in by_file {
        let text = read_source(file).with_context(|| format!("Failed to read {}", file.display()))?;
        let mut lines: Vec<String> = text.split_inclusive('\n').map(str::to_string).collect();
        for change in changes {
            let line = lines
                .get_mut(change.line - 1)
                .with_context(|| format!("{} has no line {}", file.display(), change.line))?;
            *line = restamp(line, &change.fingerprint).with_context(|| {
                format!("{}:{} is no longer a tag; run the command again", file.display(), change.line)
            })?;
        }
        write_atomically(file, &lines.concat())?;
    }
    Ok(())
}

fn write_atomically(path: &PathBuf, text: &str) -> Result<()> {
    let mut temporary = path.clone().into_os_string();
    temporary.push(".tect-tmp");
    let temporary = PathBuf::from(temporary);
    fs::write(&temporary, text).with_context(|| format!("Failed to write {}", temporary.display()))?;
    fs::rename(&temporary, path).with_context(|| format!("Failed to replace {}", path.display()))
}
