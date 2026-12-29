//! Runs plugin executables and speaks the protocol with them.

use anyhow::{bail, Context, Result};
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};
use tect_plugin::{Describe, GenerateRequest, GenerateResponse, PROTOCOL_VERSION};

/// How long a plugin may take to answer one command.
const TIMEOUT: Duration = Duration::from_secs(60);

/// Something that answers protocol commands. The executable is the real one; tests use a fake.
pub trait PluginProcess {
    /// Runs `command` with `input` on stdin and returns what the plugin printed on stdout.
    fn call(&self, command: &str, input: &[u8]) -> Result<Vec<u8>>;
}

/// A plugin executable on disk.
pub struct Executable {
    path: PathBuf,
}

impl Executable {
    pub fn new(path: PathBuf) -> Self {
        Self { path }
    }
}

impl PluginProcess for Executable {
    fn call(&self, command: &str, input: &[u8]) -> Result<Vec<u8>> {
        let name = self.path.display();
        let mut child = Command::new(&self.path)
            .arg(command)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()
            .with_context(|| format!("Failed to start the plugin {name}"))?;

        let mut stdin = child.stdin.take().context("The plugin has no stdin")?;
        let input = input.to_vec();
        let writer = thread::spawn(move || {
            // A plugin may answer without reading everything; that is not an error here.
            let _ = stdin.write_all(&input);
        });
        let mut stdout = child.stdout.take().context("The plugin has no stdout")?;
        let reader = thread::spawn(move || {
            let mut output = Vec::new();
            stdout.read_to_end(&mut output).map(|_| output)
        });

        let deadline = Instant::now() + TIMEOUT;
        let status = loop {
            if let Some(status) = child.try_wait()? {
                break status;
            }
            if Instant::now() > deadline {
                let _ = child.kill();
                let _ = child.wait();
                bail!("The plugin {name} did not answer `{command}` within {} seconds", TIMEOUT.as_secs());
            }
            thread::sleep(Duration::from_millis(10));
        };
        let _ = writer.join();
        let output = reader
            .join()
            .map_err(|_| anyhow::anyhow!("Reading the plugin output failed"))?
            .with_context(|| format!("Failed to read the output of the plugin {name}"))?;
        if !status.success() {
            bail!("The plugin {name} failed on `{command}` ({status})");
        }
        Ok(output)
    }
}

/// The executable of the plugin for `language`: `explicit` if given, else
/// `tect-gen-<language>` on `PATH`.
pub fn find_plugin(language: &str, explicit: Option<&Path>) -> Result<PathBuf> {
    if let Some(path) = explicit {
        if path.is_file() {
            return Ok(path.to_path_buf());
        }
        bail!("The plugin {} does not exist", path.display());
    }
    let name = format!("tect-gen-{language}");
    let suffixes: &[&str] = if cfg!(windows) { &[".exe", ".cmd", ".bat", ""] } else { &[""] };
    let paths = std::env::var_os("PATH").unwrap_or_default();
    for directory in std::env::split_paths(&paths) {
        for suffix in suffixes {
            let candidate = directory.join(format!("{name}{suffix}"));
            if candidate.is_file() {
                return Ok(candidate);
            }
        }
    }
    bail!("No plugin for '{language}': `{name}` is not on PATH. Install it or pass --plugin <path>.")
}

fn parse<T: serde::de::DeserializeOwned>(command: &str, output: &[u8]) -> Result<T> {
    serde_json::from_slice(output)
        .with_context(|| format!("The plugin printed invalid JSON for `{command}`"))
}

/// Asks the plugin who it is and refuses one that speaks another protocol version.
pub fn describe(process: &dyn PluginProcess) -> Result<Describe> {
    let describe: Describe = parse("describe", &process.call("describe", b"")?)?;
    if describe.protocol != PROTOCOL_VERSION {
        bail!(
            "The plugin '{}' speaks protocol {}, this Tect speaks protocol {}",
            describe.name,
            describe.protocol,
            PROTOCOL_VERSION
        );
    }
    Ok(describe)
}

pub fn generate(process: &dyn PluginProcess, request: &GenerateRequest) -> Result<GenerateResponse> {
    let input = serde_json::to_vec(request).context("Failed to encode the request")?;
    parse("generate", &process.call("generate", &input)?)
}
