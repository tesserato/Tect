use anyhow::{Context, Result};
use clap::{Parser as ClapParser, Subcommand};
use colored::Colorize;
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::PathBuf;
use std::sync::Mutex;
use tower_lsp::lsp_types::{DiagnosticSeverity, Url};
use tower_lsp::{LspService, Server};

use crate::export::vis_js;

mod analyzer;
mod combine;
mod cost;
mod engine;
mod expansion;
mod export;
mod formatter;
mod invocation;
mod lsp;
mod models;
mod source_manager;
mod state;
mod usecases;

#[cfg(test)]
mod tests;

/// Command-line interface definition for Tect.
#[derive(ClapParser)]
#[command(
    name = "tect",
    author = "Tesserato",
    version,
    propagate_version = true,
    about = "Architectural specification language & visualizer",
    long_about = r#"
Define, validate, and visualize software architectures using a
lightweight, type-safe language and rich tooling.

Tect helps you:
  • Model data flow and dependencies
  • Detect architectural issues (cycles, starvation, dead ends)
  • Generate diagrams for documentation, review, and publication

COMMON WORKFLOWS

  Validate an architecture:
    tect check main.tect

  Generate diagrams:
    tect build main.tect -o arch.html   # Interactive visualization
    tect build main.tect -o arch.mmd    # Mermaid (Markdown)
    tect build main.tect -o arch.tex    # LaTeX / TikZ

For detailed help on any command, run:
  tect <command> --help
"#
)]
struct Cli {
    #[command(subcommand)]
    command: Option<Commands>,

    /// Force stdio mode (internal use for LSP communication)
    #[arg(long, global = true, hide = true)]
    stdio: bool,

    /// Explore every path instead of each equivalent state once.
    ///
    /// Slow on branching designs; useful to cross-check the default analysis.
    #[arg(long, global = true)]
    explore_all_paths: bool,
}

#[derive(Subcommand)]
enum Commands {
    /// Generate architecture diagrams.
    ///
    /// The output format is inferred from the file extension.
    ///
    /// Supported formats:
    ///   .html  Interactive web visualization (Vis.js)
    ///   .mmd   Mermaid diagram (Markdown)
    ///   .tex   LaTeX / TikZ (LuaLaTeX)
    ///   .dot   Graphviz DOT
    ///   .json  Raw graph data
    #[command(visible_alias = "b")]
    Build {
        /// Input .tect file
        #[arg(value_name = "INPUT")]
        input: PathBuf,

        /// Output file path
        #[arg(short, long, value_name = "OUTPUT")]
        output: PathBuf,

        /// Supply a collection size as PRODUCER:BRANCH:ARTIFACT=SIZE.
        /// Repeat for each collection input dimension.
        #[arg(long = "collection-size", value_name = "PRODUCER:BRANCH:ARTIFACT=SIZE")]
        collection_sizes: Vec<String>,
    },

    /// Format Tect source code.
    ///
    /// Applies the standard Tect style:
    ///   • 4-space indentation
    ///   • Normalized token lists
    ///   • Aligned comments
    ///
    /// By default, overwrites the input file.
    #[command(visible_alias = "f")]
    Fmt {
        /// Input .tect file
        #[arg(value_name = "INPUT")]
        input: PathBuf,

        /// Write formatted output to a separate file
        #[arg(short, long, value_name = "OUTPUT")]
        output: Option<PathBuf>,
    },

    /// Validate architecture syntax and logic.
    ///
    /// Runs the full analysis pipeline:
    ///   1. Syntax parsing and grammar validation
    ///   2. Semantic analysis (symbol resolution, cycle detection)
    ///   3. Flow simulation (starvation and dead-end detection)
    ///
    /// Exits with a non-zero code if errors are found, or warnings with
    /// `--deny-warnings`.
    #[command(visible_alias = "c")]
    Check {
        /// Input .tect file
        #[arg(value_name = "INPUT")]
        input: PathBuf,

        /// Treat warnings as failures, for CI
        #[arg(long)]
        deny_warnings: bool,
    },

    /// Report how function applications grow with collection sizes.
    ///
    /// Gives a big-O bound for the whole program and for what follows each
    /// output branch. The unit is function applications, not running time.
    Cost {
        /// Input .tect file
        #[arg(value_name = "INPUT")]
        input: PathBuf,
    },

    /// List the ways the program can end, each with a shortest path to it.
    Cases {
        /// Input .tect file
        #[arg(value_name = "INPUT")]
        input: PathBuf,
    },

    /// Start the Language Server (LSP).
    ///
    /// Used by editor integrations (VS Code, Neovim, etc.)
    /// to provide autocomplete, hover documentation, and
    /// live diagnostics.
    ///
    /// Not intended for direct interactive use.
    Serve,
}

#[tokio::main]
async fn main() -> Result<()> {
    let cli = Cli::parse();

    let cmd = if cli.stdio {
        Commands::Serve
    } else {
        cli.command.unwrap_or(Commands::Serve)
    };

    let merge_policy = if cli.explore_all_paths {
        state::MergePolicy::None
    } else {
        state::MergePolicy::default()
    };

    match cmd {
        Commands::Build { input, output, collection_sizes } =>
            handle_build(input, output, collection_sizes, merge_policy),
        Commands::Fmt { input, output } => handle_fmt(input, output),
        Commands::Check { input, deny_warnings } =>
            handle_check(input, deny_warnings, merge_policy),
        Commands::Cost { input } => handle_cost(input, merge_policy),
        Commands::Cases { input } => handle_cases(input, merge_policy),
        Commands::Serve => handle_serve().await,
    }
}

fn parse_collection_sizes(
    specifications: &[String],
    structure: &models::ProgramStructure,
) -> Result<HashMap<engine::CollectionSource, usize>> {
    let mut cardinalities = HashMap::new();

    for specification in specifications {
        let (source, size) = specification.split_once('=')
            .context("collection size must use PRODUCER:BRANCH:ARTIFACT=SIZE")?;
        let size = size.parse::<usize>()
            .with_context(|| format!("invalid collection size in '{specification}'"))?;
        let mut parts = source.split(':');
        let producer_name = parts.next().filter(|part| !part.is_empty())
            .context("collection size is missing its producer name")?;
        let branch_index = parts.next()
            .context("collection size is missing its output branch index")?
            .parse::<usize>()
            .with_context(|| format!("invalid branch index in '{specification}'"))?;
        let artifact_name = parts.next().filter(|part| !part.is_empty())
            .context("collection size is missing its artifact name")?;
        if parts.next().is_some() {
            anyhow::bail!("invalid collection size source '{source}'");
        }

        let producer = structure.catalog.get(producer_name)
            .with_context(|| format!("unknown collection producer '{producer_name}'"))?;
        let branch = producer.produces.get(branch_index)
            .with_context(|| format!("producer '{producer_name}' has no output branch {branch_index}"))?;
        let output = branch.iter().find(|token|
            token.kind.name() == artifact_name
                && token.cardinality == models::Cardinality::Collection
        ).with_context(|| format!(
            "'{artifact_name}' is not a collection output of '{producer_name}' branch {branch_index}"
        ))?;

        let key = engine::CollectionSource {
            producer_uid: producer.uid,
            branch_index,
            artifact_uid: output.kind.uid(),
        };
        if cardinalities.insert(key, size).is_some() {
            anyhow::bail!("duplicate collection size for '{specification}'");
        }
    }

    Ok(cardinalities)
}

fn handle_build(
    input: PathBuf,
    output: PathBuf,
    collection_sizes: Vec<String>,
    merge_policy: state::MergePolicy,
) -> Result<()> {
    let content = fs::read_to_string(&input).context("Failed to read input file")?;
    let abs_path = fs::canonicalize(&input).unwrap_or(input.clone());
    let root_uri =
        Url::from_file_path(abs_path).map_err(|_| anyhow::anyhow!("Invalid file path"))?;

    // 1. Analyze: Parse and resolve the project structure
    let mut workspace = analyzer::Workspace::new();
    workspace.analyze(root_uri, Some(content));

    // 2. Simulate: Run the flow engine to determine graph edges and complexity
    let cardinalities = parse_collection_sizes(&collection_sizes, &workspace.structure)?;
    let mut flow = engine::Flow::new(true)
        .with_collection_cardinalities(cardinalities)
        .with_merge_policy(merge_policy);
    let graph = flow.simulate(&workspace.structure);

    // 3. Export: Generate output based on file extension
    let extension = output
        .extension()
        .and_then(|s| s.to_str())
        .unwrap_or("json");

    match extension {
        "html" => {
            let html = vis_js::generate_interactive_html(&graph);
            fs::write(&output, html)?;
            println!("{} HTML: {:?}", "Success:".green().bold(), output);
        }
        "dot" | "gv" => {
            let content = export::dot::export(&graph);
            fs::write(&output, content)?;
            println!("{} DOT: {:?}", "Success:".green().bold(), output);
        }
        "mmd" | "mermaid" => {
            let content = export::mermaid::export(&graph);
            fs::write(&output, content)?;
            println!("{} Mermaid: {:?}", "Success:".green().bold(), output);
        }
        "tex" => {
            let content = export::tikz::export(&graph);
            fs::write(&output, content)?;
            println!("{} TikZ/LaTeX: {:?}", "Success:".green().bold(), output);
        }
        _ => {
            let json = serde_json::to_string_pretty(&graph)?;
            fs::write(&output, json)?;
            println!("{} JSON: {:?}", "Success:".green().bold(), output);
        }
    }

    Ok(())
}

fn handle_fmt(input: PathBuf, output: Option<PathBuf>) -> Result<()> {
    let content = fs::read_to_string(&input).context("Failed to read input file")?;

    match formatter::format_tect_source(&content) {
        Some(formatted) => {
            let target = output.unwrap_or(input);
            fs::write(&target, formatted).context("Failed to write formatted output")?;
            println!("{} Formatted {:?}", "Success:".green().bold(), target);
            Ok(())
        }
        None => {
            eprintln!(
                "{} Failed to parse file for formatting. Check syntax errors.",
                "Error:".red().bold()
            );
            std::process::exit(1);
        }
    }
}

fn handle_cases(input: PathBuf, merge_policy: state::MergePolicy) -> Result<()> {
    let content = fs::read_to_string(&input).context("Failed to read input file")?;
    let abs_path = fs::canonicalize(&input).unwrap_or(input.clone());
    let root_uri =
        Url::from_file_path(abs_path).map_err(|_| anyhow::anyhow!("Invalid file path"))?;

    let mut workspace = analyzer::Workspace::new();
    workspace.analyze(root_uri, Some(content));

    let mut flow = engine::Flow::new(true).with_merge_policy(merge_policy);
    let graph = flow.simulate(&workspace.structure);
    if graph.use_cases.is_empty() {
        eprintln!(
            "{} No use cases: the entry point could not be analyzed. Run `tect check` first.",
            "Failure:".red().bold()
        );
        std::process::exit(1);
    }
    print!("{}", models::GraphUseCase::render_list(&graph.use_cases));
    Ok(())
}

fn handle_cost(input: PathBuf, merge_policy: state::MergePolicy) -> Result<()> {
    let content = fs::read_to_string(&input).context("Failed to read input file")?;
    let abs_path = fs::canonicalize(&input).unwrap_or(input.clone());
    let root_uri =
        Url::from_file_path(abs_path).map_err(|_| anyhow::anyhow!("Invalid file path"))?;

    let mut workspace = analyzer::Workspace::new();
    workspace.analyze(root_uri, Some(content));

    let mut flow = engine::Flow::new(true).with_merge_policy(merge_policy);
    let graph = flow.simulate(&workspace.structure);
    match graph.cost {
        Some(cost) => {
            print!("{}", cost.render_text());
            Ok(())
        }
        None => {
            eprintln!(
                "{} No cost report: the entry point could not be analyzed. Run `tect check` first.",
                "Failure:".red().bold()
            );
            std::process::exit(1);
        }
    }
}

fn handle_check(
    input: PathBuf,
    deny_warnings: bool,
    merge_policy: state::MergePolicy,
) -> Result<()> {
    let content = fs::read_to_string(&input).context("Failed to read input file")?;
    let abs_path = fs::canonicalize(&input).unwrap_or(input.clone());
    let root_uri =
        Url::from_file_path(abs_path).map_err(|_| anyhow::anyhow!("Invalid file path"))?;

    let mut workspace = analyzer::Workspace::new();
    workspace.analyze(root_uri, Some(content));

    // Run engine only if no fatal parsing errors to avoid cascading noise
    let has_fatal = workspace
        .structure
        .diagnostics
        .iter()
        .any(|d| d.severity == DiagnosticSeverity::ERROR);

    if !has_fatal {
        let mut flow = engine::Flow::new(true).with_merge_policy(merge_policy);
        let _graph = flow.simulate(&workspace.structure);
        workspace.structure.diagnostics.extend(flow.diagnostics);
    }

    let diagnostics = &workspace.structure.diagnostics;

    if diagnostics.is_empty() {
        println!("{} No issues found.", "Success:".green().bold());
        return Ok(());
    }

    let mut err_count = 0;
    let mut warn_count = 0;

    for diag in diagnostics {
        let severity_label = match diag.severity {
            DiagnosticSeverity::ERROR => {
                err_count += 1;
                "Error".red().bold()
            }
            DiagnosticSeverity::WARNING => {
                warn_count += 1;
                "Warning".yellow().bold()
            }
            DiagnosticSeverity::INFORMATION => "Info".blue().bold(),
            DiagnosticSeverity::HINT => "Hint".cyan(),
            _ => "Diagnostic".white(),
        };

        let location_str = if let Some(span) = diag.span {
            let range = workspace.source_manager.resolve_range(span);
            format!(
                "{}:{}:{}",
                workspace
                    .source_manager
                    .get_uri(span.file_id)
                    .and_then(|u| u.to_file_path().ok())
                    .and_then(|p| p.file_name().map(|n| n.to_string_lossy().to_string()))
                    .unwrap_or_else(|| "unknown".to_string()),
                range.start.line + 1,
                range.start.character + 1
            )
        } else {
            "global".to_string()
        };

        println!(
            "{}: {} {}",
            severity_label,
            format!("[{}]", location_str).dimmed(),
            diag.message
        );
        if let Some(help) = &diag.help {
            println!("  {} {}", "help:".cyan(), help);
        }
    }

    println!();
    if err_count > 0 || (deny_warnings && warn_count > 0) {
        eprintln!(
            "{} Found {} errors, {} warnings.",
            "Failure:".red().bold(),
            err_count,
            warn_count
        );
        std::process::exit(1);
    } else {
        println!(
            "{} Found {} errors, {} warnings.",
            "Success:".green().bold(),
            err_count,
            warn_count
        );
    }

    Ok(())
}

async fn handle_serve() -> Result<()> {
    let (service, socket) = LspService::build(|client| lsp::Backend {
        client,
        workspace: Mutex::new(analyzer::Workspace::new()),
        open_documents: Mutex::new(HashSet::new()),
        graph_cache: Mutex::new(HashMap::new()),
    })
    .custom_method("tect/getGraph", lsp::Backend::get_visual_graph)
    .custom_method("tect/exportGraph", lsp::Backend::get_export_content)
    .finish();

    Server::new(tokio::io::stdin(), tokio::io::stdout(), socket)
        .serve(service)
        .await;
    Ok(())
}
