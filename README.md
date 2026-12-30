Tect is a minimal (only 7 keywords), type-safe language for software architecture with rich tooling. Define variables, constants, errors and functions declaratively, analyze graph execution with bounded cycle detection, and generate interactive diagrams directly from your source.

![Demo](https://github.com/tesserato/Tect/blob/main/art/demo.gif?raw=true "Demo")

## Features

- **Architecture as Code**: Define systems using a minimal, declarative syntax with only **7 keywords** (`constant`, `variable`, `error`, `group`, `function`, `import`, `next`).
- **Graph Execution**: A root `main` function seeds execution. Data dependencies are inferred from contracts; branch-specific `next` targets constrain control continuation. Cycles are allowed: a loop is reported as a warning, and the analysis reports when a budget stops it before it can settle. Equivalent execution states are explored once; `--explore-all-paths` explores every path instead.
- **Live Visualization**: Interactive force-directed graphs to explore complex systems.
- **Universal Export**: Generate artifacts for any use case:
  - **HTML**: Interactive web graph with physics controls.
  - **Mermaid/DOT**: For embedding in Markdown/Wikis.
  - **LaTeX (TikZ)**: For academic papers and publication-quality PDFs.
  - **JSON**: For programmatic analysis.

## Quick Start

> [!WARNING]
> Early-stage project.
> Tect is very new and still evolving, so you may encounter rough edges, breaking changes, or incomplete features.
> Feedback and contributions are highly welcome — feel free to open issues, submit pull requests, or share ideas to help shape the project.

### 1. Installation

#### VS Code Extension
For the best experience, install the **Tect** [extension for VS Code](https://marketplace.visualstudio.com/items?itemName=tesserato.tect). It provides:
- Syntax highlighting and snippets.
- Go-to-definition (supports files and symbols).
- Real-time error reporting.

**Live architecture preview** Open a `.tect` file and click the "Open Chart" icon in the editor title bar to open the live architecture preview (Command `Tect: Open Architecture Preview`).
  
![Extension button](https://raw.githubusercontent.com/tesserato/Tect/refs/heads/main/art/extension-button-screenshot.jpg)

#### Alternatively, install the CLI via [crates.io](https://crates.io/crates/Tect)
```bash
cargo install Tect
```

### 2. Define Architecture (`system.tect`)
```tect
# Define artifacts
constant Config
variable UserData
variable Response
error DbError

# Define groups
group Database
group API

# Define the root entry point and function contracts
Database function main Config
    > UserData next Serve

API function Serve UserData
    > Response
```

The root file must define exactly one `main`. Imported files contribute reusable declarations and function contracts, not entry points. Dependencies are inferred from matching output and input artifacts. A branch may add `next FunctionName` to specify its control successor.

### 3. CLI Usage
```bash
# Verify logic (check for cycles, starvation, unused symbols)
tect check system.tect

# Format code
tect fmt system.tect

# Generate interactive HTML graph
tect build system.tect -o architecture.html

# Generate LaTeX/TikZ for PDF
tect build system.tect -o architecture.tex
```

### 4. Collection expansion and complexity

Tect keeps collection sizes out of the language syntax. The architecture
analyzer cannot inspect component data, so concrete cardinalities can be
provided as build metadata when known. Output branch indices are zero-based.

A function that takes one member from each of several collections says how
the members combine, with operators between its inputs. `*` is every
combination (members are reused), `~` pairs them by position (equal sizes),
parentheses group, and a comma separates independent inputs:

```tect
function Combine Paragraph * Annotation           # every pair
function Pair Paragraph ~ Annotation              # one-to-one
function Join (Paragraph ~ Annotation) * Page, Config
```

Several expanding inputs that nothing combines (`Paragraph, Annotation`) are an
error (`implicit-product`): there is no default, so say `*` or `~`. Reusing a
member in several applications would otherwise break the rule that a variable is consumed once.
Mixing `*` and `~` at one level needs parentheses. The same rule makes two different
functions taking the same variable from one output a `conflict` error: write
the choice as alternative outputs (`>` and `|`) instead.

For example, if `GenerateParagraphs` produces `[Paragraph]` and
`GenerateAnnotations` produces `[Annotation]`, the following estimates
12 combinations for a `Paragraph * Annotation` consumer that requires one
`Paragraph` and one `Annotation` (`Paragraph ~ Annotation` would be 3, and an error
for unequal sizes):

```bash
tect build system.tect -o architecture.json \
  --collection-size GenerateParagraphs:0:Paragraph=3 \
  --collection-size GenerateAnnotations:0:Annotation=4
```

The JSON graph includes a `complexity` report with static graph size,
branching, abstract analysis work, and per-consumer Cartesian expansion
estimates. Missing or ambiguous cardinalities remain unknown; the analyzer
does not invent sizes or claim to execute component invocations.

### Guidance and CI

Diagnostics for something missing or unfinished carry a stable code
(`blocked`, `conflict`, `implicit-product`, `zip-size-mismatch`, `unreachable`, `runs-after-failure`, `unhandled-error`, `unused-symbol`, `loop`, `incomplete`, `no-main`, and the link codes `link-unmapped`, `link-orphan`, `link-duplicate`, `link-outdated`, `link-no-symbol`, `link-wrong-kind`)
and a `help:` line saying what to add. `tect check --deny-warnings` also fails
on warnings, for CI.

In the editor, the same gaps offer quick fixes: add a missing starting artifact
to the outputs of `main` (the data the program starts with), or add a function
that handles an unhandled error.

### Use cases

`tect cases system.tect` lists the ways the program can end: one shortest path
to every output branch that nothing follows, successes first, failures marked.
It is linear in the size of the design, so it stays fast on large ones. The same
list is in the `use_cases` field of the JSON export.

### Cost report

`tect cost system.tect` reports how many times functions are applied as the
input collections grow, for the whole program and for what follows each output
branch:

```
Program: O(n_Annotation*n_Paragraph)
After each output branch
  main branch 0: O(n_Annotation*n_Paragraph)
```

Alternative output branches take the worst case, while steps in a sequence and
the functions that follow one branch (they all run) add. A collection
produced by an expanded function sets the size of the next expansion. A loop
that can be reached has no bound and is reported with the functions in it. The
unit is function applications, not running time, because the analyzer cannot see
inside a component. The same data is in the `cost` field of the JSON export.
An empty collection is read as having one member, so the bound also holds when a collection is empty.

### Linking code

A comment above the code ties it to the design, in any language:

```rust
// tect: function Parse #3fa91c20
fn parse(raw: RawFile) -> Result<Page, BadMarkdown> { ... }
```

`tect check system.tect --links src` reports functions with no code, tags that
name nothing in the design, duplicates, and code written against an older contract
(the optional `#` fingerprint). `tect links system.tect src` lists each function
and where it lives, and `--accept` records the current contract after you reviewed
the code. With `--lsp rust-analyzer` (or any language server) it also checks that each
tag sits above a symbol of the right kind. See [docs/links/TAGS.md](docs/links/TAGS.md).

### Generating code

`tect gen` writes a code skeleton for the design through a language plugin, an
executable named `tect-gen-<language>` that talks JSON over stdin and stdout:

```
cargo install --path plugins/tect-gen-rust   # the Rust plugin; any language can have one
tect gen system.tect --lang rust -o ./out
```

Every function, artifact and group becomes a unit of code under a link tag, so the
result is linked to the design from the start. Running `gen` again is safe: code
that is already there is never touched, and only missing units are appended. To
write a plugin for another language, see [docs/plugins/PROTOCOL.md](docs/plugins/PROTOCOL.md).

### 5. Examples

Some examples are available in the [Examples](https://github.com/tesserato/Tect/tree/main/examples) folder.

## Development

Repository development tasks are available through the Rust task runner:

```bash
cargo xtask --help
cargo xtask build
cargo xtask lint
cargo xtask lint --fix
cargo xtask run --input examples/dsbg.tect --output architecture.html
```

VS Code extension tasks are grouped under `vscode`:

```bash
cargo xtask vscode package
cargo xtask vscode install
cargo xtask vscode update-deps
```

Packaging builds and stages the server for the host platform. Cross-platform builds
can use `cargo xtask vscode build-server --target <rust-target>` followed by
`cargo xtask vscode stage-binary --target <rust-target>`.

Crate release operations are explicit:

```bash
cargo xtask release inspect
cargo xtask release prepare
cargo xtask release publish --confirm-version 0.0.8
```

The publish command pushes the release branch, publishes the crate, creates the
version tag, and pushes that tag. It requires a clean working tree and an exact
version confirmation.

Dependency maintenance has two distinct operations:

- `cargo xtask deps update` runs `cargo update`. It refreshes `Cargo.lock`
  within the version requirements already declared in the manifests; it does not
  rewrite those requirements.
- `cargo xtask deps upgrade` uses Cargo Edit to upgrade the version requirements
  in `Cargo.toml`, then refreshes `Cargo.lock`. By default it stays within
  semver-compatible versions. Pass `--incompatible` to allow breaking-version
  upgrades, or `--dry-run` to preview changes without modifying either file.

Install Cargo Edit once before using `deps upgrade`:

```bash
cargo install cargo-edit
```

Rust toolchain updates are separate: `cargo xtask toolchain update`.

`generate_codebase.ps1` remains the dedicated CodeWeaver helper and is not
managed by xtask.
