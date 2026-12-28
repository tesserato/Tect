use anyhow::{bail, Context, Result};
use serde_json::Value;

use crate::cli::ReleaseCommand;
use crate::context::ProjectContext;
use crate::process::{capture, run as run_process};

pub fn run(context: &ProjectContext, command: ReleaseCommand) -> Result<()> {
    match command {
        ReleaseCommand::Inspect => inspect(context),
        ReleaseCommand::Prepare => prepare(context),
        ReleaseCommand::Publish { confirm_version } => publish(context, &confirm_version),
    }
}

fn package_version(context: &ProjectContext) -> Result<String> {
    let output = capture(
        "cargo",
        ["metadata", "--no-deps", "--format-version", "1"],
        context.root(),
    )?;
    let metadata: Value =
        serde_json::from_slice(&output.stdout).context("Cargo returned invalid metadata JSON")?;
    version_from_metadata(&metadata)
}

fn version_from_metadata(metadata: &Value) -> Result<String> {
    let packages = metadata
        .get("packages")
        .and_then(Value::as_array)
        .context("Cargo metadata did not contain a packages array")?;
    let package = packages
        .iter()
        .find(|package| package.get("name").and_then(Value::as_str) == Some("Tect"))
        .context("Cargo metadata does not contain the Tect package")?;
    package
        .get("version")
        .and_then(Value::as_str)
        .map(str::to_owned)
        .context("Tect package metadata does not contain a version")
}

fn inspect(context: &ProjectContext) -> Result<()> {
    run_process(
        "cargo",
        ["package", "--package", "Tect", "--list", "--allow-dirty"],
        context.root(),
    )
}

fn ensure_clean_worktree(context: &ProjectContext) -> Result<()> {
    let status = capture("git", ["status", "--porcelain"], context.root())?;
    let changes = String::from_utf8_lossy(&status.stdout);
    if !changes.trim().is_empty() {
        bail!(
            "Git working tree is not clean; commit or stash changes before releasing:\n{changes}"
        );
    }
    Ok(())
}

fn current_branch(context: &ProjectContext) -> Result<String> {
    let output = capture(
        "git",
        ["rev-parse", "--abbrev-ref", "HEAD"],
        context.root(),
    )?;
    let branch = String::from_utf8_lossy(&output.stdout).trim().to_owned();
    if branch.is_empty() || branch == "HEAD" {
        bail!("cannot release from a detached HEAD; check out a named branch first");
    }
    Ok(branch)
}

fn ensure_tag_available(context: &ProjectContext, tag: &str) -> Result<()> {
    let local = capture("git", ["tag", "--list", tag], context.root())?;
    if !String::from_utf8_lossy(&local.stdout).trim().is_empty() {
        bail!("Git tag '{tag}' already exists locally");
    }

    let remote_reference = format!("refs/tags/{tag}");
    let remote = capture(
        "git",
        [
            "ls-remote".to_owned(),
            "--tags".to_owned(),
            "origin".to_owned(),
            remote_reference,
        ],
        context.root(),
    )?;
    if !String::from_utf8_lossy(&remote.stdout).trim().is_empty() {
        bail!("Git tag '{tag}' already exists on remote 'origin'");
    }
    Ok(())
}

fn validate_release_state(context: &ProjectContext, version: &str) -> Result<String> {
    ensure_clean_worktree(context)?;
    let branch = current_branch(context)?;
    ensure_tag_available(context, &format!("v{version}"))?;
    Ok(branch)
}

fn build_release_artifacts(context: &ProjectContext) -> Result<()> {
    run_process(
        "cargo",
        ["doc", "--package", "Tect", "--no-deps"],
        context.root(),
    )?;
    run_process(
        "cargo",
        ["package", "--package", "Tect", "--allow-dirty"],
        context.root(),
    )
}

fn prepare(context: &ProjectContext) -> Result<()> {
    let version = package_version(context)?;
    validate_release_state(context, &version)?;
    build_release_artifacts(context)?;
    println!("Release v{version} is prepared; nothing has been published or pushed.");
    Ok(())
}

fn publish(context: &ProjectContext, confirmed_version: &str) -> Result<()> {
    let version = package_version(context)?;
    if confirmed_version != version {
        bail!(
            "release confirmation mismatch: requested '{confirmed_version}', package version is '{version}'"
        );
    }

    let branch = validate_release_state(context, &version)?;
    build_release_artifacts(context)?;

    run_process("git", ["push", "origin", &branch], context.root())
        .context("could not push the release branch")?;

    run_process(
        "cargo",
        ["publish", "--package", "Tect"],
        context.root(),
    )
    .context("crate publication failed; no release tag was created")?;

    let tag = format!("v{version}");
    let message = format!("Release version {version}");
    run_process(
        "git",
        ["tag", "-a", &tag, "-m", &message],
        context.root(),
    )
    .with_context(|| {
        format!("crate v{version} was published, but creating Git tag '{tag}' failed")
    })?;

    run_process("git", ["push", "origin", &tag], context.root()).with_context(|| {
        format!("crate v{version} was published and tagged locally, but pushing '{tag}' failed")
    })?;

    println!("Published Tect v{version} and pushed tag {tag}.");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn extracts_the_tect_package_version_from_cargo_metadata() {
        let metadata = serde_json::json!({
            "packages": [
                {"name": "xtask", "version": "0.1.0"},
                {"name": "Tect", "version": "0.0.8"}
            ]
        });
        assert_eq!(version_from_metadata(&metadata).unwrap(), "0.0.8");
    }
}
