//! One `tect gen` run: ask the plugin, weave its units into the files, write the result.

use super::host::{self, PluginProcess};
use super::weave::{weave, Woven};
use crate::fs_util::write_atomically;
use crate::links::check::Design;
use anyhow::{bail, Context, Result};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Component, Path, PathBuf};
use tect_plugin::{GenerateRequest, GenerationModel, PROTOCOL_VERSION};

/// A file the run would write.
#[derive(Debug)]
pub struct PlannedFile {
    /// As the plugin named it, for reports.
    pub relative: String,
    pub path: PathBuf,
    pub existing: Option<String>,
    pub woven: Woven,
}

impl PlannedFile {
    pub fn changed(&self) -> bool {
        self.woven.changed(self.existing.as_deref())
    }
}

/// Everything a run would do, before anything is written.
#[derive(Debug)]
pub struct Plan {
    pub files: Vec<PlannedFile>,
    /// Messages from the plugin.
    pub diagnostics: Vec<String>,
}

/// A plugin path must stay inside the output directory.
fn inside(relative: &str) -> Result<PathBuf> {
    let path = Path::new(relative);
    let safe = !relative.is_empty() && path.components().all(|part| matches!(part, Component::Normal(_)));
    if !safe {
        bail!("The plugin asked for the file '{relative}', which is not a relative path inside the output directory");
    }
    Ok(path.to_path_buf())
}

/// Asks the plugin for the code of `model` and works out what each file becomes.
pub fn plan(
    process: &dyn PluginProcess,
    model: GenerationModel,
    options: BTreeMap<String, String>,
    design: &Design,
    out: &Path,
) -> Result<Plan> {
    let description = host::describe(process)?;
    let response = host::generate(process, &GenerateRequest { protocol: PROTOCOL_VERSION, model, options })?;

    let mut seen = BTreeSet::new();
    let mut files = Vec::new();
    for file in &response.files {
        if !seen.insert(file.path.clone()) {
            bail!("The plugin planned the file '{}' twice", file.path);
        }
        let path = out.join(inside(&file.path)?);
        let existing = match fs::read_to_string(&path) {
            Ok(text) => Some(text),
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => None,
            Err(error) => return Err(error).with_context(|| format!("Failed to read {}", path.display())),
        };
        let woven = weave(existing.as_deref(), file, &description.comment_prefix, design);
        files.push(PlannedFile { relative: file.path.clone(), path, existing, woven });
    }
    Ok(Plan { files, diagnostics: response.diagnostics })
}

/// Writes the files of `plan` that change.
pub fn write(plan: &Plan) -> Result<()> {
    for file in plan.files.iter().filter(|file| file.changed()) {
        if let Some(parent) = file.path.parent() {
            fs::create_dir_all(parent).with_context(|| format!("Failed to create {}", parent.display()))?;
        }
        write_atomically(&file.path, &file.woven.text)?;
    }
    Ok(())
}
