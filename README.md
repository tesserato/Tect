Tect is a minimal (only 7 keywords), type-safe language for software architecture with rich tooling. Define variables, constants, errors and functions declaratively, analyze graph execution with bounded cycle detection, and generate interactive diagrams directly from your source.

![Demo](https://github.com/tesserato/Tect/blob/main/art/demo.gif?raw=true "Demo")

## Features

- **Architecture as Code**: Define systems using a minimal, declarative syntax with only **7 keywords** (`constant`, `variable`, `error`, `group`, `function`, `import`, `next`).
- **Graph Execution**: A root `main` function seeds execution. Data dependencies are inferred from contracts; branch-specific `next` targets constrain control continuation. Cycles are allowed and bounded analysis reports when it cannot settle.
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

### 4. Examples

Some examples are available in the [Examples](https://github.com/tesserato/Tect/tree/main/examples) folder.




