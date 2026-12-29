//! # Tect Logical Models
//!
//! Defines the core architectural entities, the Intermediate Representation (IR),
//! and the diagnostic structures used across the compiler pipeline.

use crate::combine::ExpansionExpr;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::hash::{Hash, Hasher};
use std::sync::Arc;
use tower_lsp::lsp_types::{DiagnosticSeverity, DiagnosticTag};

// --- Hashing Helper ---

/// Computes a deterministic hash for a given name string.
///
/// This function uses a custom FNV-1a implementation to ensure cross-platform
/// and cross-run determinism, which is essential for consistent UIDs in
/// serialized outputs (like JSON or stable graph generation).
pub fn hash_name(name: &str) -> u32 {
    let mut hash: u32 = 0x811c9dc5;
    for byte in name.bytes() {
        hash ^= byte as u32;
        hash = hash.wrapping_mul(0x01000193);
    }
    hash
}

// --- Source Management Types ---

/// A unique identifier for a source file within the `SourceManager`.
pub type FileId = u32;

/// Represents a span of text in a source file.
///
/// A span corresponds to a contiguous range of bytes within a specific file.
/// It is used for error reporting and mapping IR elements back to the source code.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Span {
    /// The ID of the file containing this span.
    pub file_id: FileId,
    /// The simplified 0-indexed byte offset of the start of the span.
    pub start: usize,
    /// The simplified 0-indexed byte offset of the end of the span.
    pub end: usize,
}

impl Span {
    pub fn new(file_id: FileId, start: usize, end: usize) -> Self {
        Self {
            file_id,
            start,
            end,
        }
    }
}

/// Represents a compiler diagnostic message including context information.
///
/// This structure holds the information required to report an error or warning
/// to the user, potentially including a specific source span.
#[derive(Debug, Clone)]
pub struct DiagnosticWithContext {
    /// ID of the file associated with the diagnostic.
    pub file_id: FileId,
    /// The specific span within the file, if applicable.
    pub span: Option<Span>,
    /// The diagnostic message intended for the user.
    pub message: String,
    /// The severity level (Error, Warning, Information, Hint).
    pub severity: DiagnosticSeverity,
    /// Additional tags (e.g., Unnecessary, Deprecated).
    pub tags: Vec<DiagnosticTag>,
    /// Stable identifier of the kind of diagnostic, for tooling and documentation.
    pub code: Option<DiagnosticCode>,
    /// What to do about it, phrased as advice to the person designing.
    pub help: Option<String>,
    /// Edits that resolve it, offered by the editor as quick fixes.
    pub fixes: Vec<QuickFix>,
}

/// A titled insertion of text, applied by the editor on request.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct QuickFix {
    pub title: String,
    /// The text to replace; zero-width to insert.
    pub range: Span,
    pub text: String,
}

impl DiagnosticWithContext {
    pub fn new(
        file_id: FileId,
        span: Option<Span>,
        message: impl Into<String>,
        severity: DiagnosticSeverity,
    ) -> Self {
        Self {
            file_id,
            span,
            message: message.into(),
            severity,
            tags: Vec::new(),
            code: None,
            help: None,
            fixes: Vec::new(),
        }
    }

    pub fn with_code(mut self, code: DiagnosticCode) -> Self {
        self.code = Some(code);
        self
    }

    pub fn with_help(mut self, help: impl Into<String>) -> Self {
        self.help = Some(help.into());
        self
    }

    pub fn with_fix(mut self, fix: QuickFix) -> Self {
        self.fixes.push(fix);
        self
    }

    pub fn with_fixes(mut self, fixes: impl IntoIterator<Item = QuickFix>) -> Self {
        self.fixes.extend(fixes);
        self
    }

    pub fn with_tags(mut self, tags: Vec<DiagnosticTag>) -> Self {
        self.tags = tags;
        self
    }
}

/// The kinds of diagnostic that point at something missing or unfinished.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum DiagnosticCode {
    /// The architecture has no entry point.
    NoMain,
    /// A function cannot run because an input is not available.
    Blocked,
    /// An error is produced and nothing consumes it.
    UnhandledError,
    /// A symbol is defined and never used.
    UnusedSymbol,
    /// Execution returns to a state it already visited.
    Loop,
    /// A function never runs, because its inputs are never available.
    Unreachable,
    /// A function runs on a path where an error is still unhandled.
    RunsAfterFailure,
    /// Two functions take the same token, which can be consumed once.
    Conflict,
    /// A `zip` function met collections of different sizes.
    ZipSizeMismatch,
    /// A function expands over several collections without saying how to combine them.
    ImplicitProduct,
    /// The analysis stopped at a budget before settling.
    Incomplete,
    /// A function of the design has no tag in the code.
    LinkUnmapped,
    /// A tag in the code names something the design does not define.
    LinkOrphan,
    /// A symbol of the design is tagged more than once.
    LinkDuplicate,
    /// The contract changed after a tag was written.
    LinkOutdated,
    /// Nothing the language server knows follows a tag.
    LinkNoSymbol,
    /// A tag sits above a symbol of the wrong kind.
    LinkWrongKind,
}

impl DiagnosticCode {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::NoMain => "no-main",
            Self::Blocked => "blocked",
            Self::UnhandledError => "unhandled-error",
            Self::UnusedSymbol => "unused-symbol",
            Self::Loop => "loop",
            Self::Unreachable => "unreachable",
            Self::RunsAfterFailure => "runs-after-failure",
            Self::Conflict => "conflict",
            Self::ZipSizeMismatch => "zip-size-mismatch",
            Self::ImplicitProduct => "implicit-product",
            Self::Incomplete => "incomplete",
            Self::LinkUnmapped => "link-unmapped",
            Self::LinkOrphan => "link-orphan",
            Self::LinkDuplicate => "link-duplicate",
            Self::LinkOutdated => "link-outdated",
            Self::LinkNoSymbol => "link-no-symbol",
            Self::LinkWrongKind => "link-wrong-kind",
        }
    }
}

// --- Core Logic ---

/// Defines the cardinality of a token or data element.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, PartialOrd)]
pub enum Cardinality {
    /// Represents a single item.
    Unitary,
    /// Represents a collection of items (e.g., list, set).
    Collection,
}

/// Semantic relationship type for edges in the architectural graph.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum EdgeRelation {
    /// Resembles value propagation.
    DataFlow,
    /// Represents terminal signal flow.
    TerminalFlow,
    /// Represents error propagation flow.
    ErrorFlow,
    /// Represents logical control flow (branching, sequencing).
    ControlFlow,
    /// Represents a direct function call relationship.
    Call,
}

// --- Type Definitions (Archetypes) ---

/// Represents a logical grouping of functions or components.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub struct Group {
    /// Unique identifier for the group (hash of name).
    pub uid: u32,
    /// The user-facing name of the group.
    pub name: String,
    /// Optional documentation string.
    pub documentation: Option<String>,
}

impl Group {
    pub fn new(name: String, documentation: Option<String>) -> Self {
        Self {
            uid: hash_name(&name),
            name,
            documentation,
        }
    }
}

/// Represents a constant value definition in the IR.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub struct Constant {
    /// Unique identifier for the constant (hash of name).
    pub uid: u32,
    /// The name of the constant.
    pub name: String,
    /// Optional documentation.
    pub documentation: Option<String>,
}

impl Constant {
    pub fn new(name: String, documentation: Option<String>) -> Self {
        Self {
            uid: hash_name(&name),
            name,
            documentation,
        }
    }
}

/// Represents a variable definition in the IR.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub struct Variable {
    /// Unique identifier for the variable (hash of name).
    pub uid: u32,
    /// The name of the variable.
    pub name: String,
    /// Optional documentation.
    pub documentation: Option<String>,
}

impl Variable {
    pub fn new(name: String, documentation: Option<String>) -> Self {
        Self {
            uid: hash_name(&name),
            name,
            documentation,
        }
    }
}

/// Represents an error type definition in the IR.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub struct Error {
    /// Unique identifier for the error (hash of name).
    pub uid: u32,
    /// The name of the error.
    pub name: String,
    /// Optional documentation.
    pub documentation: Option<String>,
}

impl Error {
    pub fn new(name: String, documentation: Option<String>) -> Self {
        Self {
            uid: hash_name(&name),
            name,
            documentation,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub enum Kind {
    Constant(Arc<Constant>),
    Variable(Arc<Variable>),
    Error(Arc<Error>),
}

impl Kind {
    /// Returns the unique identifier of the inner kind.
    pub fn uid(&self) -> u32 {
        match self {
            Kind::Constant(c) => c.uid,
            Kind::Variable(v) => v.uid,
            Kind::Error(e) => e.uid,
        }
    }

    /// Returns the name of the inner kind.
    pub fn name(&self) -> &str {
        match self {
            Kind::Constant(c) => &c.name,
            Kind::Variable(v) => &v.name,
            Kind::Error(e) => &e.name,
        }
    }

    pub fn docs(&self) -> Option<&str> {
        match self {
            Kind::Constant(c) => c.documentation.as_deref(),
            Kind::Variable(v) => v.documentation.as_deref(),
            Kind::Error(e) => e.documentation.as_deref(),
        }
    }
}

// --- Contract Entities ---

/// Represents a token instance utilized in a function signature or flow.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub struct Token {
    /// Unique identifier from the associated type (Kind).
    pub uid: u32,
    /// The kind of the token (Constant, Variable, or Error).
    pub kind: Kind,
    /// The cardinality of the token usage (Unitary or Collection).
    pub cardinality: Cardinality,
}

impl Token {
    /// Creates a token with a deterministic UID based on context.
    pub fn new(kind: Kind, cardinality: Cardinality, uid: u32) -> Self {
        Self {
            uid,
            kind,
            cardinality,
        }
    }
}

/// An explicit successor attached to one output branch.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BranchTarget {
    /// Name of the function selected after this branch.
    pub function_name: String,
    /// Source location of the target reference.
    pub span: Span,
}

/// Represents a function definition in the IR.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Function {
    /// Unique identifier for the function (hash of name).
    pub uid: u32,
    /// The function's name.
    pub name: String,
    /// Optional documentation.
    pub documentation: Option<String>,
    /// List of tokens consumed (input arguments).
    pub consumes: Vec<Token>,
    /// List of tokens produced (return values), supporting multiple output paths.
    pub produces: Vec<Vec<Token>>,
    /// Explicit successors keyed by output-branch index.
    #[serde(default, skip_serializing_if = "HashMap::is_empty")]
    pub branch_next: HashMap<usize, BranchTarget>,
    /// The inputs the signature combines with `*` or `~`, one expression per
    /// comma-separated item that has an operator.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub expansion: Vec<ExpansionExpr>,
    /// The logical group this function belongs to (if any).
    pub group: Option<Arc<Group>>,
}

impl Function {

    pub fn new(
        name: String,
        documentation: Option<String>,
        consumes: Vec<Token>,
        produces: Vec<Vec<Token>>,
        group: Option<Arc<Group>>,
    ) -> Self {
        Self {
            uid: hash_name(&name),
            name,
            documentation,
            consumes,
            produces,
            branch_next: HashMap::new(),
            expansion: Vec::new(),
            group,
        }
    }

    pub fn new_skeleton(
        name: String,
        documentation: Option<String>,
        group: Option<Arc<Group>>,
    ) -> Self {
        Self {
            uid: hash_name(&name),
            name,
            documentation,
            consumes: Vec::new(),
            produces: Vec::new(),
            branch_next: HashMap::new(),
            expansion: Vec::new(),
            group,
        }
    }
}

// --- Intermediate Representation ---

/// Represents the complete structure of a parsed Tect program.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct ProgramStructure {
    /// Map of artifact names to their definitions (Kind).
    pub artifacts: HashMap<String, Kind>,
    /// Map of group names to Group definitions.
    pub groups: HashMap<String, Arc<Group>>,
    /// Map of function names to Function definitions.
    pub catalog: HashMap<String, Arc<Function>>,
    /// The root architecture's entry-point function, when one is declared.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub entrypoint: Option<String>,
    /// Symbol table for looking up definition spans and occurrences.
    pub symbol_table: HashMap<u32, SymbolMetadata>,
    /// Where edits that extend a function's definition go, by function uid.
    #[serde(skip)]
    pub function_layouts: HashMap<u32, FunctionLayout>,
    /// Diagnostics collected during parsing and analysis.
    #[serde(skip)]
    pub diagnostics: Vec<DiagnosticWithContext>,
}

/// Insertion points in a function's source, for generated edits.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FunctionLayout {
    /// The whole input list, without trailing whitespace.
    pub inputs: Option<Span>,
    /// Zero-width span after the first output branch, if there is one.
    pub first_output_end: Option<Span>,
    /// Zero-width span after the whole definition, outputs included.
    pub definition_end: Span,
}

// --- Flow Entities ---

/// Represents a node in the execution graph suitable for visualization or analysis.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Node {
    /// Unique identifier for the node.
    pub uid: u32,
    /// The function associated with this node.
    pub function: Arc<Function>,
    /// Indicates if this is an artificial start node.
    pub is_artificial_graph_start: bool,
    /// Indicates if this is an artificial end node.
    pub is_artificial_graph_end: bool,
    /// Indicates if this is an artificial error termination node.
    pub is_artificial_error_termination: bool,
}

impl PartialEq for Node {
    fn eq(&self, other: &Self) -> bool {
        self.uid == other.uid
            && self.is_artificial_graph_start == other.is_artificial_graph_start
            && self.is_artificial_graph_end == other.is_artificial_graph_end
            && self.is_artificial_error_termination == other.is_artificial_error_termination
    }
}
impl Eq for Node {}

// Manual Hash to match PartialEq and avoid hashing Arc<Function> content redundantly
impl Hash for Node {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.uid.hash(state);
        self.is_artificial_graph_start.hash(state);
        self.is_artificial_graph_end.hash(state);
        self.is_artificial_error_termination.hash(state);
    }
}

impl Node {
    /// Creates a new graph node from a function definition.
    pub fn new(function: Arc<Function>) -> Self {
        Self {
            uid: function.uid,
            function,
            is_artificial_graph_start: false,
            is_artificial_graph_end: false,
            is_artificial_error_termination: false,
        }
    }

    pub fn new_artificial(name: String, is_start: bool, is_end: bool, is_error: bool) -> Self {
        let uid = hash_name(&name);
        let func = Arc::new(Function::new(
            name,
            Some("Engine-generated boundary node".to_string()),
            vec![],
            vec![],
            None,
        ));
        Self {
            uid,
            function: func,
            is_artificial_graph_start: is_start,
            is_artificial_graph_end: is_end,
            is_artificial_error_termination: is_error,
        }
    }
}

// --- Graph Entities ---

/// Represents a directed edge in the execution graph.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub struct Edge {
    /// UID of the source node.
    pub from_node_uid: u32,
    /// UID of the destination node.
    pub to_node_uid: u32,
    /// The token being carried along this edge.
    pub token: Token,
    /// The relationship type of this edge.
    pub relation: EdgeRelation,
}

/// One consumer's potential Cartesian expansion in an analyzed graph.
/// Why an expansion count is or is not exact.
#[derive(Debug, Clone, Copy, Default, Serialize, Deserialize, PartialEq, Eq, Hash)]
#[serde(rename_all = "snake_case")]
pub enum ExpansionResolution {
    /// At least one uniquely identified source has no supplied member count.
    #[default]
    UnknownCardinality,
    /// Every source and cardinality is unambiguous and the product is representable.
    Exact,
    /// At least one input can be supplied by multiple collection sources.
    AmbiguousSources,
    /// Repeated artifact requirements cannot reuse one collection occurrence.
    RepeatedInput,
    /// The product of known cardinalities exceeds the supported integer range.
    Overflow,
    /// A `zip` function was given collections of different known sizes.
    SizeMismatch,
}

/// One consumer's potential Cartesian expansion in an analyzed graph.
#[derive(Debug, Clone, Default, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub struct GraphExpansionEstimate {
    pub consumer_uid: u32,
    pub input_artifact_uids: Vec<u32>,
    /// Number of possible collection-producing contracts for each input dimension.
    pub source_candidate_counts: Vec<usize>,
    /// Supplied cardinalities; None means the source is unknown or ambiguous.
    pub cardinalities: Vec<Option<usize>>,
    /// Repeated artifact inputs require distinct collection occurrences.
    pub has_repeated_artifact_dimensions: bool,
    /// Cartesian product when every dimension has one known source and size.
    pub combinations: Option<usize>,
    /// Classification that distinguishes unknown, ambiguous, repeated, and overflowing cases.
    #[serde(default)]
    pub resolution: ExpansionResolution,
}

/// Structural and observed complexity information attached to an analyzed graph.
#[derive(Debug, Clone, Default, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub struct GraphComplexity {
    /// Number of declared function nodes, excluding synthetic boundary nodes.
    pub static_function_nodes: usize,
    /// Number of potential static data-flow and control-flow edges.
    pub static_dependency_edges: usize,
    /// Maximum number of distinct static successors of any function.
    pub max_static_out_degree: usize,
    /// Number of input and output contract slots visited while building indexes.
    pub input_contract_slots_indexed: usize,
    pub output_contract_slots_indexed: usize,
    /// Candidate successor functions whose input contracts were probed.
    pub successor_candidates_probed: usize,
    /// Number of abstract function transitions explored by the analyzer.
    pub analysis_transitions: usize,
    /// Number of abstract output token occurrences added during analysis.
    pub abstract_token_occurrences_produced: usize,
    /// Number of logical component applications with fully derived bindings.
    #[serde(default)]
    pub logical_invocations_derived: usize,
    /// Number of enumerated member-wise applications in expansion groups.
    #[serde(default)]
    pub expanded_invocations_derived: usize,
    /// Largest pending analysis frontier observed by the analyzer.
    pub max_pending_executions: usize,
    /// Executions skipped because an equivalent state was already explored.
    #[serde(default)]
    pub paths_merged: usize,
    /// Estimated Cartesian expansion combinations, or None when cardinality
    /// metadata is missing or ambiguous.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub estimated_expansion_combinations: Option<usize>,
    /// Per-consumer collection expansion estimates.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub expansion_estimates: Vec<GraphExpansionEstimate>,
}

/// Represents the full execution graph.
#[derive(Debug, Clone, Default, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub struct Graph {
    /// The collection of nodes in the graph.
    pub nodes: Vec<Node>,
    /// The collection of edges connecting the nodes.
    pub edges: Vec<Edge>,
    /// Logical applications derived from abstract input occurrences.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub logical_invocations: Vec<crate::invocation::LogicalInvocation>,
    /// Collection expansions identified during abstract path analysis.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub expansion_groups: Vec<crate::invocation::ExpansionGroup>,
    /// Optional complexity report. Older graph JSON without this field remains valid.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub complexity: Option<GraphComplexity>,
    /// Growth of function applications with collection sizes, when the entry point ran.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cost: Option<GraphCost>,
    /// One shortest path to each way the program can end.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub use_cases: Vec<GraphUseCase>,
}

/// A collection size that the cost bounds are expressed in.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct GraphSizeVariable {
    pub name: String,
    pub producer: String,
    pub artifact: String,
    pub producer_uid: u32,
    pub branch_index: usize,
    pub artifact_uid: u32,
}

/// One way the program can end, with a shortest path that reaches it.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct GraphUseCase {
    /// Functions from the entry point to the one that ends the run.
    pub steps: Vec<String>,
    /// `None` when the final function has no outputs.
    pub final_branch_index: Option<usize>,
    /// What the final branch outputs.
    pub outputs: Vec<String>,
    /// True when the final branch outputs an error.
    pub is_failure: bool,
}

impl GraphUseCase {
    /// A plain-text list, success paths first.
    pub fn render_list(cases: &[GraphUseCase]) -> String {
        let mut ordered: Vec<&GraphUseCase> = cases.iter().collect();
        ordered.sort_by_key(|case| (case.is_failure, case.steps.len()));
        let mut text = String::new();
        for (index, case) in ordered.iter().enumerate() {
            let outcome = if case.outputs.is_empty() { "nothing".to_string() } else { case.outputs.join(", ") };
            text.push_str(&format!(
                "{}. {} — ends with {}{}\n   {}\n",
                index + 1,
                case.steps.last().map(String::as_str).unwrap_or(""),
                outcome,
                if case.is_failure { " (failure)" } else { "" },
                case.steps.join(" -> "),
            ));
        }
        text
    }
}

/// A bound on function applications.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct GraphCostBound {
    /// `O(...)` in the size variables, `0`, or `unbounded`.
    pub applications: String,
    /// The functions of the loop that prevents a bound; empty when bounded.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub loop_functions: Vec<String>,
}

/// The cost of everything that can happen after one output branch.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct GraphBranchCost {
    pub function_uid: u32,
    pub function_name: String,
    pub branch_index: usize,
    pub bound: GraphCostBound,
}

/// How many times functions are applied as input collections grow.
///
/// The unit is function applications, not running time: the analyzer cannot see
/// inside a component.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct GraphCost {
    pub size_variables: Vec<GraphSizeVariable>,
    /// Worst case over the alternative paths from the entry point.
    pub program: GraphCostBound,
    pub branches: Vec<GraphBranchCost>,
    /// Functions whose number of applications could not be determined (ambiguous
    /// or repeated collection inputs); they are counted as one application.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unresolved_functions: Vec<String>,
}

impl GraphCost {
    /// A plain-text report for terminals and editor hovers.
    pub fn render_text(&self) -> String {
        let mut text = String::from(
            "Function applications as collection sizes grow (not running time).\n",
        );
        if !self.size_variables.is_empty() {
            text.push_str("\nSizes\n");
            for variable in &self.size_variables {
                text.push_str(&format!(
                    "  {}: members of '{}' produced by '{}' (branch {})\n",
                    variable.name, variable.artifact, variable.producer, variable.branch_index
                ));
            }
        }
        text.push_str(&format!("\nProgram: {}\n", Self::render_bound(&self.program)));
        if !self.branches.is_empty() {
            text.push_str("\nAfter each output branch\n");
            for branch in &self.branches {
                text.push_str(&format!(
                    "  {} branch {}: {}\n",
                    branch.function_name, branch.branch_index, Self::render_bound(&branch.bound)
                ));
            }
        }
        if !self.unresolved_functions.is_empty() {
            text.push_str(&format!(
                "\nCounted as one application, because their collection inputs are ambiguous or repeated: {}\n",
                self.unresolved_functions.join(", ")
            ));
        }
        text
    }

    fn render_bound(bound: &GraphCostBound) -> String {
        if bound.loop_functions.is_empty() {
            bound.applications.clone()
        } else {
            format!("unbounded (loop through {})", bound.loop_functions.join(", "))
        }
    }
}

// --- Symbol Metadata ---

/// Metadata supporting symbol lookup and "go to definition".
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SymbolMetadata {
    /// The name of the symbol.
    pub name: String,
    /// The span where the symbol is defined.
    pub definition_span: Span,
    /// List of spans wherever the symbol is referenced.
    pub occurrences: Vec<Span>,
}
