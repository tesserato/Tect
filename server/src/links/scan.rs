//! Finds the tags in a source tree.

use super::tag::{parse_text, Tag};
use anyhow::{Context, Result};
use ignore::WalkBuilder;
use std::fs;
use std::path::{Path, PathBuf};

/// Files above this size are not source code worth reading for tags.
const MAX_FILE_BYTES: u64 = 1024 * 1024;

/// A tag and the file it was found in.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FileTag {
    pub file: PathBuf,
    pub tag: Tag,
}

impl FileTag {
    /// `path:line`, for messages.
    pub fn location(&self) -> String {
        format!("{}:{}", self.file.display(), self.tag.line)
    }
}

/// Every tag under `roots`, ordered by file and line. Respects `.gitignore` files, skips
/// hidden entries, binary files and files over 1 MiB.
pub fn scan(roots: &[PathBuf]) -> Result<Vec<FileTag>> {
    let mut found = Vec::new();
    for root in roots {
        let walker = WalkBuilder::new(root).require_git(false).build();
        for entry in walker {
            let entry = entry.with_context(|| format!("Failed to walk {}", root.display()))?;
            if !entry.file_type().is_some_and(|kind| kind.is_file()) {
                continue;
            }
            if let Some(text) = read_source(entry.path()) {
                found.extend(
                    parse_text(&text)
                        .into_iter()
                        .map(|tag| FileTag { file: entry.path().to_path_buf(), tag }),
                );
            }
        }
    }
    found.sort_by(|a, b| (&a.file, a.tag.line).cmp(&(&b.file, b.tag.line)));
    found.dedup();
    Ok(found)
}

/// The text of a source file, `None` for anything that is too large, binary or unreadable.
pub fn read_source(path: &Path) -> Option<String> {
    let metadata = fs::metadata(path).ok()?;
    if metadata.len() > MAX_FILE_BYTES {
        return None;
    }
    let bytes = fs::read(path).ok()?;
    if bytes.contains(&0) {
        return None;
    }
    String::from_utf8(bytes).ok()
}
