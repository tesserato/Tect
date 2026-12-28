use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{bail, Context, Result};

use crate::cli::VscodeCommand;
use crate::context::ProjectContext;
use crate::process::{npm_executable, npx_executable, run as run_process};

const SUPPORTED_TARGETS: &[&str] = &[
    "x86_64-unknown-linux-gnu",
    "x86_64-pc-windows-msvc",
    "x86_64-apple-darwin",
    "aarch64-apple-darwin",
];

pub fn run(context: &ProjectContext, command: VscodeCommand) -> Result<()> {
    match command {
        VscodeCommand::BuildServer { target } => build_server(context, &target),
        VscodeCommand::StageBinary { target, source } => {
            stage_binary(context, &target, source.as_deref())
        }
        VscodeCommand::Prepare => prepare(context),
        VscodeCommand::Compile => compile(context),
        VscodeCommand::Package { target } => {
            let target = target.unwrap_or_else(host_target);
            package(context, &target)
        }
        VscodeCommand::Install { vsix } => install(context, vsix.as_deref()),
        VscodeCommand::UpdateDeps => update_dependencies(context),
    }
}

fn validate_target(target: &str) -> Result<()> {
    if SUPPORTED_TARGETS.contains(&target) {
        Ok(())
    } else {
        bail!(
            "unsupported VS Code server target '{target}'; supported targets: {}",
            SUPPORTED_TARGETS.join(", ")
        )
    }
}

fn host_target() -> String {
    match (std::env::consts::OS, std::env::consts::ARCH) {
        ("windows", "x86_64") => "x86_64-pc-windows-msvc".to_owned(),
        ("linux", "x86_64") => "x86_64-unknown-linux-gnu".to_owned(),
        ("macos", "x86_64") => "x86_64-apple-darwin".to_owned(),
        ("macos", "aarch64") => "aarch64-apple-darwin".to_owned(),
        (os, arch) => format!("{arch}-unknown-{os}"),
    }
}

fn executable_name(target: &str) -> Result<&'static str> {
    validate_target(target)?;
    Ok(if target == "x86_64-pc-windows-msvc" {
        "tect.exe"
    } else {
        "tect"
    })
}

fn staged_filename(target: &str) -> Result<&'static str> {
    validate_target(target)?;
    Ok(match target {
        "x86_64-unknown-linux-gnu" => "tect-x86_64-unknown-linux-gnu",
        "x86_64-pc-windows-msvc" => "tect-x86_64-pc-windows-msvc.exe",
        "x86_64-apple-darwin" => "tect-x86_64-apple-darwin",
        "aarch64-apple-darwin" => "tect-aarch64-apple-darwin",
        _ => unreachable!("target was validated above"),
    })
}

fn build_server(context: &ProjectContext, target: &str) -> Result<()> {
    validate_target(target)?;
    run_process(
        "cargo",
        [
            "build",
            "--package",
            "Tect",
            "--release",
            "--target",
            target,
        ],
        context.root(),
    )
}

fn stage_binary(
    context: &ProjectContext,
    target: &str,
    source: Option<&Path>,
) -> Result<PathBuf> {
    let executable = executable_name(target)?;
    let filename = staged_filename(target)?;
    let source = source
        .map(|path| context.resolve(path))
        .unwrap_or_else(|| {
            context
                .root()
                .join("target")
                .join(target)
                .join("release")
                .join(executable)
        });
    if !source.is_file() {
        bail!("Tect server binary does not exist: {}", source.display());
    }

    let bin_dir = context.extension_dir().join("bin");
    fs::create_dir_all(&bin_dir)
        .with_context(|| format!("could not create {}", bin_dir.display()))?;
    let destination = bin_dir.join(filename);
    fs::copy(&source, &destination).with_context(|| {
        format!(
            "could not stage {} as {}",
            source.display(),
            destination.display()
        )
    })?;

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mut permissions = fs::metadata(&destination)?.permissions();
        permissions.set_mode(0o755);
        fs::set_permissions(&destination, permissions)?;
    }

    println!("Staged {} for {target}", destination.display());
    Ok(destination)
}

fn prepare(context: &ProjectContext) -> Result<()> {
    let extension_dir = context.extension_dir();
    fs::create_dir_all(&extension_dir)?;

    let license = context.root().join("LICENSE");
    if !license.is_file() {
        bail!("repository LICENSE file is missing: {}", license.display());
    }
    fs::copy(&license, extension_dir.join("LICENSE"))
        .context("could not copy the repository LICENSE into the VS Code extension")?;

    let extension_readme = extension_dir.join("README.md");
    if !extension_readme.exists() {
        fs::copy(context.root().join("README.md"), &extension_readme)
            .context("could not copy the repository README into the VS Code extension")?;
    }

    Ok(())
}

fn compile(context: &ProjectContext) -> Result<()> {
    run_process(
        npm_executable(),
        ["run", "compile"],
        &context.extension_dir(),
    )
}

fn package(context: &ProjectContext, target: &str) -> Result<()> {
    build_server(context, target)?;
    stage_binary(context, target, None)?;
    prepare(context)?;

    let extension_dir = context.extension_dir();
    run_process(npm_executable(), ["ci"], &extension_dir)?;
    run_process(npm_executable(), ["run", "compile"], &extension_dir)?;
    run_process(npm_executable(), ["run", "package"], &extension_dir)?;
    run_process(
        npx_executable(),
        ["@vscode/vsce", "package"],
        &extension_dir,
    )
}

fn install(context: &ProjectContext, requested_vsix: Option<&Path>) -> Result<()> {
    let extension_dir = context.extension_dir();
    let vsix = match requested_vsix {
        Some(path) => context.resolve(path),
        None => {
            let mut candidates = Vec::new();
            for entry in fs::read_dir(&extension_dir)
                .with_context(|| format!("could not read {}", extension_dir.display()))?
            {
                let path = entry?.path();
                let is_vsix = path
                    .extension()
                    .and_then(|extension| extension.to_str())
                    .is_some_and(|extension| extension.eq_ignore_ascii_case("vsix"));
                if is_vsix {
                    candidates.push(path);
                }
            }
            candidates.sort();

            match candidates.as_slice() {
                [only] => only.clone(),
                [] => bail!("no VSIX package found in {}", extension_dir.display()),
                _ => bail!(
                    "multiple VSIX packages found in {}; pass --vsix to select one",
                    extension_dir.display()
                ),
            }
        }
    };

    if !vsix.is_file() {
        bail!("VSIX package does not exist: {}", vsix.display());
    }

    let vsix = vsix
        .to_str()
        .context("VSIX path is not valid UTF-8")?
        .to_owned();
    let code = if cfg!(windows) { "code.cmd" } else { "code" };
    run_process(code, ["--install-extension", &vsix, "--force"], context.root())
}

fn update_dependencies(context: &ProjectContext) -> Result<()> {
    let extension_dir = context.extension_dir();
    run_process(
        npx_executable(),
        ["npm-check-updates", "-u", "--deep"],
        &extension_dir,
    )?;
    run_process(npm_executable(), ["install"], &extension_dir)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn maps_all_supported_targets_to_extension_asset_names() {
        assert_eq!(
            staged_filename("x86_64-unknown-linux-gnu").unwrap(),
            "tect-x86_64-unknown-linux-gnu"
        );
        assert_eq!(
            staged_filename("x86_64-pc-windows-msvc").unwrap(),
            "tect-x86_64-pc-windows-msvc.exe"
        );
        assert_eq!(
            staged_filename("x86_64-apple-darwin").unwrap(),
            "tect-x86_64-apple-darwin"
        );
        assert_eq!(
            staged_filename("aarch64-apple-darwin").unwrap(),
            "tect-aarch64-apple-darwin"
        );
    }

    #[test]
    fn rejects_targets_without_extension_support() {
        assert!(staged_filename("aarch64-unknown-linux-gnu").is_err());
    }
}
