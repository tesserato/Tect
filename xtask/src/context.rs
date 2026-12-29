use std::path::{Path, PathBuf};

use anyhow::{Context, Result};

/// Paths and repository identity shared by every xtask command.
#[derive(Debug, Clone)]
pub struct ProjectContext {
    root: PathBuf,
}

impl ProjectContext {
    pub fn discover() -> Result<Self> {
        let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        let root = manifest_dir
            .parent()
            .context("xtask manifest directory has no repository parent")?
            .canonicalize()
            .context("could not resolve the Tect repository root")?;

        Ok(Self { root })
    }

    pub fn root(&self) -> &Path {
        &self.root
    }

    /// Resolve a user-supplied path relative to the repository, unless absolute.
    pub fn resolve(&self, path: &Path) -> PathBuf {
        if path.is_absolute() {
            path.to_path_buf()
        } else {
            self.root.join(path)
        }
    }

    pub fn extension_dir(&self) -> PathBuf {
        self.root.join("extensions").join("vscode")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn resolves_relative_paths_from_repository_root() {
        let context = ProjectContext::discover().unwrap();
        assert_eq!(
            context.resolve(Path::new("examples/dsbg.tect")),
            context.root().join("examples/dsbg.tect")
        );
    }

    #[test]
    fn preserves_absolute_paths() {
        let context = ProjectContext::discover().unwrap();
        let absolute = context.root().join("absolute.tect");
        assert_eq!(context.resolve(&absolute), absolute);
    }
}
