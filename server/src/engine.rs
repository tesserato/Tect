//! Bounded graph-driven architectural analysis.
//!
//! Static data dependencies are inferred from contracts and are independent of
//! declaration order. An output branch may additionally constrain its
//! successor with an explicit `next` target. Abstract analysis starts at the
//! root `main` function and never treats an exhausted budget as success.

use crate::invocation::{
    ArtifactOccurrenceId, CollectionInput, CollectionInstance,
    CollectionInstanceId, CollectionProducer, ExpansionGroup, ExpansionGroupId,
    ExpansionPlanningStatus, InputBinding, InvocationPlanner, LogicalInvocation,
    LogicalInvocationId,
};
use crate::combine::{normalize, top_level_items, CombinationError};
use crate::cost::{self, Cost, CostGraph, Polynomial, Symbol};
use crate::usecases;
use crate::expansion::{estimate_collection_expansions, ExpansionEstimate, SizeVariable};
use crate::models::*;
use crate::state::{MergeKey, MergePolicy, StateKey};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::sync::Arc;
use tower_lsp::lsp_types::DiagnosticSeverity;

/// Result of matching a function contract against one abstract occurrence pool.
pub enum Consumed {
    /// All inputs matched. Collection occurrences bound to unitary inputs are
    /// returned so the caller can identify this application's expansion group.
    AllTokens {
        edges: Vec<Edge>,
        expansion_sources: Vec<CollectionInstanceId>,
        matched_inputs: Vec<MatchedInput>,
    },
    /// Some inputs are unavailable. The attempt has not changed the pool.
    SomeTokens(Vec<Token>),
}

/// One function-contract input matched to an abstract artifact occurrence.
#[derive(Debug, Clone)]
pub struct MatchedInput {
    pub input_index: usize,
    pub required_cardinality: Cardinality,
    pub token: Token,
}

/// Provenance and optional exact cardinality for a collection occurrence.
#[derive(Debug, Clone)]
struct CollectionProvenance {
    id: CollectionInstanceId,
    producer: CollectionProducer,
    source: Option<CollectionSource>,
    size: Option<usize>,
}

/// Tokens left at the end of one explored path.
pub struct Leftovers {
    pub variables: Vec<Token>,
    pub errors: Vec<Token>,
    pub constants: Vec<Token>,
}

/// Status of bounded graph analysis.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FlowStatus {
    /// Every explored path reached a terminal state without unresolved errors.
    Complete,
    /// A path could not execute a required successor, or the root entry point is invalid.
    Blocked,
    /// A recurrence or analysis limit left at least one path unresolved.
    Incomplete,
}

/// Abstract artifact occurrences available on one analysis path.
#[derive(Clone)]
pub struct TokenPool {
    pub variables: Vec<Token>,
    pub errors: Vec<Token>,
    pub constants: Vec<Token>,
    pub token_to_origin_node: HashMap<u32, Arc<Node>>,
    /// Output branch that introduced each abstract occurrence.
    pub token_to_origin_branch: HashMap<u32, usize>,
    /// Expansion group that caused an occurrence to represent grouped results.
    pub token_to_expansion_group: HashMap<u32, ExpansionGroupId>,
    collection_provenance: HashMap<u32, CollectionProvenance>,
    pub constants_used: HashSet<u32>,
    next_token_uid: u32,
}

impl TokenPool {
    /// Creates a pool seeded with external inputs attributed to the start node.
    pub fn new(initial_requirements: Vec<Token>, initial_node: Arc<Node>) -> Self {
        let next_token_uid = initial_requirements
            .iter()
            .map(|token| token.uid)
            .max()
            .unwrap_or(0)
            .wrapping_add(1);
        let mut pool = Self {
            variables: Vec::new(),
            errors: Vec::new(),
            constants: Vec::new(),
            token_to_origin_node: HashMap::new(),
            token_to_origin_branch: HashMap::new(),
            token_to_expansion_group: HashMap::new(),
            collection_provenance: HashMap::new(),
            constants_used: HashSet::new(),
            next_token_uid,
        };
        for token in initial_requirements {
            pool.token_to_origin_node.insert(token.uid, initial_node.clone());
            if token.cardinality == Cardinality::Collection {
                pool.collection_provenance.insert(token.uid, CollectionProvenance {
                    id: CollectionInstanceId(u64::from(token.uid)),
                    producer: CollectionProducer::ExternalInput,
                    source: None,
                    size: None,
                });
            }
            match &token.kind {
                Kind::Variable(..) => pool.variables.push(token),
                Kind::Error(..) => pool.errors.push(token),
                Kind::Constant(..) => pool.constants.push(token),
            }
        }
        pool
    }

    fn allocate_token_uid(&mut self) -> u32 {
        let start = self.next_token_uid;
        loop {
            let candidate = self.next_token_uid;
            self.next_token_uid = self.next_token_uid.wrapping_add(1);
            if !self.token_to_origin_node.contains_key(&candidate) {
                return candidate;
            }
            assert_ne!(
                self.next_token_uid, start,
                "Tect exhausted the token occurrence identifier space"
            );
        }
    }

    /// Adds one output branch to this abstract path with fresh occurrence identities.
    ///
    /// Unit outputs of an expanded application become one abstract collection
    /// of logical results. Explicit collection outputs keep their own supplied
    /// cardinality; they are not flattened into the expansion group.
    #[allow(clippy::too_many_arguments)]
    pub fn produce(
        &mut self,
        tokens: Vec<Token>,
        producer: Arc<Node>,
        branch_index: usize,
        application_id: Option<LogicalInvocationId>,
        expansion_group: Option<ExpansionGroupId>,
        expanded_size: Option<usize>,
        collection_cardinalities: &HashMap<CollectionSource, usize>,
        next_collection_id: &mut u64,
    ) -> Result<(), ()> {
        let collection_count = tokens.iter().filter(|token|
            token.cardinality == Cardinality::Collection ||
                (expansion_group.is_some() && token.cardinality == Cardinality::Unitary)
        ).count();
        let collection_count = u64::try_from(collection_count).map_err(|_| ())?;
        let next_collection_id_value = (*next_collection_id)
            .checked_add(collection_count)
            .ok_or(())?;
        let mut collection_id = *next_collection_id;

        for mut token in tokens {
            let declared_collection = token.cardinality == Cardinality::Collection;
            token.uid = self.allocate_token_uid();
            if expansion_group.is_some() && !declared_collection {
                token.cardinality = Cardinality::Collection;
            }

            self.token_to_origin_node.insert(token.uid, producer.clone());
            self.token_to_origin_branch.insert(token.uid, branch_index);
            if let Some(group) = expansion_group {
                self.token_to_expansion_group.insert(token.uid, group);
            }

            if token.cardinality == Cardinality::Collection {
                let source = CollectionSource {
                    producer_uid: producer.uid,
                    branch_index,
                    artifact_uid: token.kind.uid(),
                };
                let producer_identity = if let Some(group) = expansion_group {
                    CollectionProducer::ExpansionGroup(group)
                } else {
                    CollectionProducer::LogicalInvocation(application_id.ok_or(())?)
                };
                let size = if expansion_group.is_some() && !declared_collection {
                    expanded_size
                } else {
                    collection_cardinalities.get(&source).copied()
                };
                self.collection_provenance.insert(token.uid, CollectionProvenance {
                    id: CollectionInstanceId(collection_id),
                    producer: producer_identity,
                    source: Some(source),
                    size,
                });
                collection_id += 1;
            }

            match &token.kind {
                Kind::Variable(..) => self.variables.push(token),
                Kind::Error(..) => self.errors.push(token),
                Kind::Constant(..) => self.constants.push(token),
            }
        }
        *next_collection_id = next_collection_id_value;
        Ok(())
    }

    fn collection_provenance(&self, occurrence_id: u32) -> Option<&CollectionProvenance> {
        self.collection_provenance.get(&occurrence_id)
    }

    /// Atomically matches all required inputs, using distinct token occurrences.
    pub fn try_to_consume(&mut self, requirements: Vec<Token>, destination: Arc<Node>) -> Consumed {
        // Build one occurrence index per artifact category and kind. This
        // changes repeated input matching from repeated full-pool scans to
        // one O(T) index build followed by O(1)-amortized lookups.
        let mut candidates_by_kind: HashMap<(u8, u32), Vec<Token>> = HashMap::new();
        for token in &self.variables {
            candidates_by_kind.entry((0, token.kind.uid())).or_default().push(token.clone());
        }
        for token in &self.errors {
            candidates_by_kind.entry((1, token.kind.uid())).or_default().push(token.clone());
        }
        for token in &self.constants {
            candidates_by_kind.entry((2, token.kind.uid())).or_default().push(token.clone());
        }

        let mut cursors: HashMap<(u8, u32), usize> = HashMap::new();
        let mut edges = Vec::new();
        let mut consumed_in_step: Vec<Token> = Vec::new();
        let mut consumed_ids = HashSet::new();
        let mut missing = Vec::new();
        let mut expansion_sources = Vec::new();

        let mut matched_inputs = Vec::new();
        for (input_index, req) in requirements.iter().enumerate() {
            let category = match &req.kind {
                Kind::Variable(..) => 0,
                Kind::Error(..) => 1,
                Kind::Constant(..) => 2,
            };
            let key = (category, req.kind.uid());
            let cursor = cursors.entry(key).or_insert(0);
            let matched = candidates_by_kind.get(&key)
                .and_then(|tokens| tokens.get(*cursor))
                .cloned();

            match matched {
                Some(token) => {
                    if let Some(origin) = self.token_to_origin_node.get(&token.uid) {
                        *cursor += 1;
                        if req.cardinality == Cardinality::Unitary
                            && token.cardinality == Cardinality::Collection
                        {
                            let collection_id = self.collection_provenance(token.uid)
                                .map(|collection| collection.id)
                                .unwrap_or(CollectionInstanceId(u64::from(token.uid)));
                            expansion_sources.push(collection_id);
                        }
                        matched_inputs.push(MatchedInput {
                            input_index,
                            required_cardinality: req.cardinality,
                            token: token.clone(),
                        });
                        edges.push(Edge {
                            from_node_uid: origin.uid,
                            to_node_uid: destination.uid,
                            token: token.clone(),
                            relation: EdgeRelation::DataFlow,
                        });
                        consumed_ids.insert(token.uid);
                        consumed_in_step.push(token);
                    } else {
                        missing.push(req.clone());
                    }
                }
                None => missing.push(req.clone()),
            }
        }

        if !missing.is_empty() {
            return Consumed::SomeTokens(missing);
        }

        for used in &consumed_in_step {
            if matches!(used.kind, Kind::Constant(..)) {
                self.constants_used.insert(used.uid);
            }
        }
        self.variables.retain(|token| !consumed_ids.contains(&token.uid));
        self.errors.retain(|token| !consumed_ids.contains(&token.uid));
        Consumed::AllTokens { edges, expansion_sources, matched_inputs }
    }

    pub fn get_leftover_tokens(&self) -> Leftovers {
        Leftovers {
            variables: self.variables.clone(),
            errors: self.errors.clone(),
            constants: self.constants
                .iter()
                .filter(|token| !self.constants_used.contains(&token.uid))
                .cloned()
                .collect(),
        }
    }
}

/// Immutable inputs shared by every step of one simulation.
struct StepContext<'a> {
    structure: &'a ProgramStructure,
    nodes_by_uid: &'a HashMap<u32, Arc<Node>>,
    consumers_by_kind: &'a HashMap<u32, Vec<Arc<Function>>>,
}

/// An execution that continues from one output branch.
struct Successor {
    branch_index: usize,
    function: Arc<Function>,
    pool: TokenPool,
}

/// A function's inputs matched and consumed, before its application is recorded.
struct Consumption {
    consumed_pool: TokenPool,
    expansion_group: Option<ExpansionGroupId>,
    matched_inputs: Vec<MatchedInput>,
}

impl Consumption {
    /// The key under which equivalent executions are merged, if this one may be.
    ///
    /// Executions that bind collections carry per-path identities and are not merged.
    fn merge_key(&self, function_uid: u32) -> Option<MergeKey> {
        let binds_collection = self.matched_inputs.iter()
            .any(|input| input.token.cardinality == Cardinality::Collection);
        if binds_collection {
            return None;
        }
        MergeKey::new(&self.consumed_pool, function_uid)
    }
}

/// A consumed execution with its logical application recorded.
struct Binding {
    consumed_pool: TokenPool,
    application_id: Option<LogicalInvocationId>,
    expanded_size: Option<usize>,
    expansion_group: Option<ExpansionGroupId>,
}

/// A diagnostic located at the definition of `function_uid`.
fn function_diagnostic(
    structure: &ProgramStructure,
    function_uid: u32,
    message: String,
    severity: DiagnosticSeverity,
) -> DiagnosticWithContext {
    let span = structure.symbol_table.get(&function_uid).map(|meta| meta.definition_span);
    DiagnosticWithContext::new(span.map_or(0, |span| span.file_id), span, message, severity)
}

/// The error for a function whose inputs are not all available.
///
/// With `explain_unproduced`, inputs that no function produces are called out.
fn blocked_error(
    structure: &ProgramStructure,
    function: &Function,
    missing: &[Token],
    explain_unproduced: bool,
) -> DiagnosticWithContext {
    let mut names: Vec<String> = missing.iter()
        .map(|token| token.kind.name().to_string())
        .collect();
    names.sort();
    names.dedup();
    let mut message = format!(
        "Flow Error: Function '{}' is blocked. Missing inputs: [{}]",
        function.name,
        names.join(", ")
    );
    if explain_unproduced {
        let never_produced = explain_unproduced_names(structure, &names);
        if !never_produced.is_empty() {
            message.push_str(&format!(
                ". {} never produced by any function",
                never_produced.join(", ")
            ));
        }
    }
    let help = if explain_unproduced_names(structure, &names).is_empty() {
        format!(
            "'{}' is produced elsewhere but is not available on this path; \
             check that the branch which should lead here outputs it.",
            names.join("', '")
        )
    } else {
        format!(
            "Nothing outputs {}. Add a function that produces it, or list it among the outputs of 'main', \
             the data the program starts with.",
            explain_unproduced_names(structure, &names).join(", ")
        )
    };
    let mut diagnostic = function_diagnostic(structure, function.uid, message, DiagnosticSeverity::ERROR)
        .with_code(DiagnosticCode::Blocked)
        .with_help(help);
    for name in names.iter().filter(|name| !is_produced_by_any_function(structure, name)) {
        if let Some(fix) = declare_as_entry_output(structure, name) {
            diagnostic = diagnostic.with_fix(fix);
        }
    }
    diagnostic
}

/// Quick fix: let the entry point supply `artifact`. The outputs of `main` are
/// the data the program starts with.
fn declare_as_entry_output(structure: &ProgramStructure, artifact: &str) -> Option<QuickFix> {
    let entry = structure.catalog.get(structure.entrypoint.as_deref()?)?;
    let layout = structure.function_layouts.get(&entry.uid)?;
    let (at, text) = match layout.first_output_end {
        Some(end) => (end, format!(", {artifact}")),
        None => (layout.definition_end, format!("\n    > {artifact}")),
    };
    Some(QuickFix {
        title: format!("Add '{artifact}' to the data '{}' starts with", entry.name),
        range: at,
        text,
    })
}

/// Quick fix: a function that takes `error`, placed after its producer.
fn handler_stub(
    structure: &ProgramStructure,
    producer: &Function,
    error: &str,
) -> Option<QuickFix> {
    let layout = structure.function_layouts.get(&producer.uid)?;
    let name = (0..).map(|n| if n == 0 { format!("Handle{error}") } else { format!("Handle{error}{n}") })
        .find(|candidate| !structure.catalog.contains_key(candidate))?;
    Some(QuickFix {
        title: format!("Add a function '{name}' that handles '{error}'"),
        range: layout.definition_end,
        text: format!("\n\nfunction {name} {error}"),
    })
}

/// The quoted names among `names` that no function produces.
fn explain_unproduced_names(structure: &ProgramStructure, names: &[String]) -> Vec<String> {
    names.iter()
        .filter(|name| !is_produced_by_any_function(structure, name))
        .map(|name| format!("'{}'", name))
        .collect()
}

struct PendingExecution {
    function: Arc<Function>,
    pool: TokenPool,
    /// Exact execution states on this path only; the same state on a separate
    /// branch is not a cycle.
    history: HashSet<StateKey>,
}

fn is_produced_by_any_function(structure: &ProgramStructure, token_name: &str) -> bool {
    structure.catalog.values()
        .flat_map(|function| function.produces.iter().flatten())
        .any(|token| token.kind.name() == token_name)
}

/// Derive a stable abstract occurrence identity from a collection and member index.
///
/// Cantor pairing keeps member IDs distinct across collections; the high offset
/// keeps them disjoint from the analyzer's u32 token-occurrence namespace.
fn collection_member_occurrence_id(
    collection: CollectionInstanceId,
    index: usize,
) -> Option<ArtifactOccurrenceId> {
    let a = u128::from(collection.0);
    let b = u128::try_from(index).ok()?;
    let diagonal = a.checked_add(b)?;
    let paired = diagonal
        .checked_mul(diagonal.checked_add(1)?)?
        .checked_div(2)?
        .checked_add(b)?;
    let occurrence = (1u128 << 32).checked_add(paired)?;
    u64::try_from(occurrence).ok().map(ArtifactOccurrenceId)
}

/// Identifies one collection-valued output contract in the static architecture.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct CollectionSource {
    pub producer_uid: u32,
    pub branch_index: usize,
    pub artifact_uid: u32,
}

/// Structural and abstract-analysis complexity counters for one simulation.
///
/// These metrics are observational: they do not influence graph traversal or
/// scheduling. Static graph size is captured before runtime edges are added.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct FlowMetrics {
    pub static_nodes: usize,
    pub static_edges: usize,
    pub max_static_out_degree: usize,
    pub input_contract_slots_indexed: usize,
    pub output_contract_slots_indexed: usize,
    pub successor_candidates_probed: usize,
    pub analysis_transitions: usize,
    pub abstract_token_occurrences_produced: usize,
    pub logical_invocations_derived: usize,
    pub expanded_invocations_derived: usize,
    pub max_pending_executions: usize,
    /// Executions skipped because an equivalent state was already explored.
    pub paths_merged: usize,
    pub expansion_estimates: Vec<ExpansionEstimate>,
    pub size_variables: Vec<SizeVariable>,
    /// Sum of estimated collection combinations, or None if any estimate
    /// cannot be resolved from unambiguous host-supplied cardinalities.
    pub estimated_expansion_combinations: Option<usize>,
}

/// Manages the static architecture graph and bounded abstract analysis.
pub struct Flow {
    pub nodes: Vec<Arc<Node>>,
    pub edges: Vec<Edge>,
    pub pools: Vec<TokenPool>,
    pub deduplicate_edges: bool,
    pub diagnostics: Vec<DiagnosticWithContext>,
    pub status: FlowStatus,
    /// Maximum number of abstract function transitions explored across all paths.
    pub max_transitions: usize,
    pub merge_policy: MergePolicy,
    /// Functions that follow each executed output branch, as explored.
    function_branches: BTreeMap<(u32, usize), BTreeSet<u32>>,
    cost: Option<GraphCost>,
    use_cases: Vec<GraphUseCase>,
    /// Functions that ran at least once, including those with no output branches.
    executed_functions: BTreeSet<u32>,
    /// Conflicting function pairs already reported, with the artifact they compete for.
    reported_conflicts: HashSet<(u32, u32, u32)>,
    /// Complexity counters collected during the most recent simulation.
    pub metrics: FlowMetrics,
    /// Expansion groups derived during abstract path analysis.
    pub expansion_groups: Vec<ExpansionGroup>,
    /// Logical applications whose input bindings were established during analysis.
    pub logical_invocations: Vec<LogicalInvocation>,
    /// Maximum number of expanded logical applications to enumerate.
    pub max_expanded_invocations: usize,
    collection_cardinalities: HashMap<CollectionSource, usize>,
    next_logical_invocation_id: u64,
    next_collection_instance_id: u64,
}

impl Flow {
    pub fn new(deduplicate_edges: bool) -> Self {
        Self {
            nodes: Vec::new(),
            edges: Vec::new(),
            pools: Vec::new(),
            deduplicate_edges,
            diagnostics: Vec::new(),
            status: FlowStatus::Complete,
            max_transitions: 10_000,
            merge_policy: MergePolicy::default(),
            function_branches: BTreeMap::new(),
            cost: None,
            use_cases: Vec::new(),
            executed_functions: BTreeSet::new(),
            reported_conflicts: HashSet::new(),
            metrics: FlowMetrics::default(),
            expansion_groups: Vec::new(),
            logical_invocations: Vec::new(),
            max_expanded_invocations: 10_000,
            collection_cardinalities: HashMap::new(),
            next_logical_invocation_id: 0,
            next_collection_instance_id: u64::from(u32::MAX) + 1,
        }
    }

    /// Chooses whether equivalent executions are explored once or per path.
    pub fn with_merge_policy(mut self, merge_policy: MergePolicy) -> Self {
        self.merge_policy = merge_policy;
        self
    }

    /// Overrides the transition budget for analysis tests.
    #[cfg(test)]
    pub fn with_max_transitions(mut self, max_transitions: usize) -> Self {
        self.max_transitions = max_transitions;
        self
    }

    /// Overrides the expanded invocation budget for analysis tests.
    ///
    /// An exact expansion larger than this limit remains represented as a
    /// bounded expansion group and marks the analysis incomplete.
    #[cfg(test)]
    pub fn with_max_expanded_invocations(mut self, max_expanded_invocations: usize) -> Self {
        self.max_expanded_invocations = max_expanded_invocations;
        self
    }

    /// Supplies collection cardinalities as architectural-analysis metadata.
    ///
    /// Keys identify producer output contracts, not source-language symbols.
    /// Missing or ambiguous sizes remain unresolved in the expansion report.
    pub fn with_collection_cardinalities(
        mut self,
        cardinalities: HashMap<CollectionSource, usize>,
    ) -> Self {
        self.collection_cardinalities = cardinalities;
        self
    }

    /// Builds the source-order-independent architecture graph and explores it
    /// from the root function up to the configured analysis budget.
    pub fn simulate(&mut self, structure: &ProgramStructure) -> Graph {
        self.nodes.clear();
        self.edges.clear();
        self.pools.clear();
        self.function_branches.clear();
        self.cost = None;
        self.use_cases.clear();
        self.executed_functions.clear();
        self.reported_conflicts.clear();
        self.diagnostics.clear();
        self.status = FlowStatus::Complete;
        self.metrics = FlowMetrics::default();
        self.expansion_groups.clear();
        self.logical_invocations.clear();
        self.next_logical_invocation_id = 0;
        self.next_collection_instance_id = u64::from(u32::MAX) + 1;

        let initial_node = Arc::new(Node::new_artificial(
            "InitialNode".to_string(), true, false, false,
        ));
        let final_node = Arc::new(Node::new_artificial(
            "FinalNode".to_string(), false, true, false,
        ));
        let fatal_node = Arc::new(Node::new_artificial(
            "FatalErrors".to_string(), false, false, true,
        ));

        let mut functions: Vec<Arc<Function>> = structure.catalog.values().cloned().collect();
        functions.sort_by_key(|function| function.uid);
        let nodes_by_uid: HashMap<u32, Arc<Node>> = functions.iter()
            .map(|function| (function.uid, Arc::new(Node::new(function.clone()))))
            .collect();
        self.nodes.extend(nodes_by_uid.values().cloned());

        // Index consumers by artifact kind once. This avoids rescanning every
        // function for every producer output (quadratic in function count).
        let mut consumers_by_kind: HashMap<u32, Vec<Arc<Function>>> = HashMap::new();
        for consumer in &functions {
            let mut indexed_kinds = HashSet::new();
            for required in &consumer.consumes {
                if indexed_kinds.insert(required.kind.uid()) {
                    consumers_by_kind
                        .entry(required.kind.uid())
                        .or_default()
                        .push(consumer.clone());
                }
            }
        }

        // Static data-flow edges are potential dependencies, not assertions that
        // every consumer executes on every path.
        for producer in &functions {
            let Some(source_node) = nodes_by_uid.get(&producer.uid) else { continue };
            for (branch_index, branch) in producer.produces.iter().enumerate() {
                for output in branch {
                    if let Some(consumers) = consumers_by_kind.get(&output.kind.uid()) {
                        for consumer in consumers {
                            self.edges.push(Edge {
                                from_node_uid: source_node.uid,
                                to_node_uid: consumer.uid,
                                token: output.clone(),
                                relation: EdgeRelation::DataFlow,
                            });
                        }
                    }
                }

                if let Some(target) = producer.branch_next.get(&branch_index) {
                    if let Some(destination) = structure.catalog.get(&target.function_name) {
                        if let Some(destination_node) = nodes_by_uid.get(&destination.uid) {
                            if let Some(token) = branch.first() {
                                self.edges.push(Edge {
                                    from_node_uid: source_node.uid,
                                    to_node_uid: destination_node.uid,
                                    token: token.clone(),
                                    relation: EdgeRelation::ControlFlow,
                                });
                            }
                        }
                    }
                }
            }
        }

        self.metrics.static_nodes = functions.len();
        self.metrics.static_edges = self.edges.iter()
            .map(|edge| (
                edge.from_node_uid,
                edge.to_node_uid,
                edge.token.uid,
                edge.relation.clone(),
            ))
            .collect::<HashSet<_>>()
            .len();
        self.metrics.input_contract_slots_indexed = functions.iter()
            .map(|function| function.consumes.len())
            .sum();
        self.metrics.output_contract_slots_indexed = functions.iter()
            .flat_map(|function| function.produces.iter())
            .map(Vec::len)
            .sum();
        let mut static_destinations: HashMap<u32, HashSet<u32>> = HashMap::new();
        for edge in &self.edges {
            static_destinations.entry(edge.from_node_uid)
                .or_default()
                .insert(edge.to_node_uid);
        }
        self.metrics.max_static_out_degree = static_destinations.values()
            .map(HashSet::len)
            .max()
            .unwrap_or(0);
        (self.metrics.expansion_estimates, self.metrics.size_variables) =
            estimate_collection_expansions(&functions, &self.collection_cardinalities);
        self.metrics.estimated_expansion_combinations =
            if self.metrics.expansion_estimates.iter().all(|estimate|
                estimate.combinations.is_some()
            ) {
                self.metrics.expansion_estimates.iter().try_fold(0usize, |total, estimate| {
                    total.checked_add(estimate.combinations.unwrap_or(0))
                })
            } else {
                None
            };

        self.warn_about_implicit_products(structure);

        // Keep the static graph available to the editor, but never execute an
        // IR whose parsing, imports, or symbol resolution already failed.
        if structure.diagnostics.iter().any(|diagnostic|
            diagnostic.severity == DiagnosticSeverity::ERROR
        ) {
            self.status = FlowStatus::Blocked;
            return self.finish_graph();
        }

        let Some(entry_name) = structure.entrypoint.as_deref() else {
            self.status = FlowStatus::Blocked;
            if structure.diagnostics.iter().all(|d| d.severity != DiagnosticSeverity::ERROR) {
                self.diagnostics.push(
                    DiagnosticWithContext::new(
                        0,
                        None,
                        "The root architecture must define a function named 'main'.",
                        DiagnosticSeverity::ERROR,
                    )
                    .with_code(DiagnosticCode::NoMain)
                    .with_help(
                        "Add `function main` and list the data the program starts with as its \
                         outputs, for example `> Request`.",
                    ),
                );
            }
            return self.finish_graph();
        };
        let Some(entry) = structure.catalog.get(entry_name).cloned() else {
            self.status = FlowStatus::Blocked;
            self.diagnostics.push(DiagnosticWithContext::new(
                0,
                None,
                format!("The root entry point '{}' does not resolve to a function.", entry_name),
                DiagnosticSeverity::ERROR,
            ));
            return self.finish_graph();
        };
        let Some(entry_node) = nodes_by_uid.get(&entry.uid).cloned() else {
            self.status = FlowStatus::Blocked;
            self.diagnostics.push(DiagnosticWithContext::new(
                0,
                None,
                format!("The root entry point '{}' has no graph node.", entry_name),
                DiagnosticSeverity::ERROR,
            ));
            return self.finish_graph();
        };

        // Seed external artifacts exclusively from the root main contract.
        let initial_pool = TokenPool::new(entry.consumes.clone(), initial_node.clone());
        for token in &entry.consumes {
            self.edges.push(Edge {
                from_node_uid: initial_node.uid,
                to_node_uid: entry_node.uid,
                token: token.clone(),
                relation: EdgeRelation::DataFlow,
            });
        }
        if !entry.consumes.is_empty() {
            self.nodes.insert(0, initial_node.clone());
        }

        let mut pending = VecDeque::new();
        pending.push_back(PendingExecution {
            function: entry.clone(),
            pool: initial_pool.clone(),
            history: HashSet::new(),
        });
        self.metrics.max_pending_executions = pending.len();
        let mut transitions = 0usize;
        let mut loop_closures: Vec<Arc<Function>> = Vec::new();
        let mut reached_limit = false;
        let mut reported_blocked = HashSet::new();
        let mut reported_errors = HashSet::new();
        let mut reported_after_failure = HashSet::new();
        let mut visited = HashSet::new();

        let context = StepContext {
            structure,
            nodes_by_uid: &nodes_by_uid,
            consumers_by_kind: &consumers_by_kind,
        };

        while let Some(current) = pending.pop_front() {
            if transitions >= self.max_transitions {
                reached_limit = true;
                self.pools.push(current.pool);
                self.pools.extend(pending.drain(..).map(|execution| execution.pool));
                break;
            }

            let fingerprint = StateKey::new(&current.pool, current.function.uid);
            if current.history.contains(&fingerprint) {
                // The repeated state is explored from its first occurrence, so
                // stopping here loses nothing; the loop itself is reported.
                if !loop_closures.iter().any(|function| function.uid == current.function.uid) {
                    loop_closures.push(current.function.clone());
                }
                self.pools.push(current.pool);
                continue;
            }
            let mut path_history = current.history.clone();
            path_history.insert(fingerprint);

            let Some(node) = nodes_by_uid.get(&current.function.uid).cloned() else {
                transitions += 1;
                self.metrics.analysis_transitions += 1;
                continue;
            };

            let consumption = self.consume(
                &context, &current.function, current.pool, &node, &mut reported_blocked,
            );
            // Executions that reach an equivalent state have the same future, so
            // only the first one is explored. Their consumption edges are already
            // recorded above, and they do not count against the budget.
            if self.merge_policy == MergePolicy::Exact {
                if let Some(key) = consumption.as_ref()
                    .and_then(|consumption| consumption.merge_key(current.function.uid))
                {
                    if !visited.insert(key) {
                        self.metrics.paths_merged += 1;
                        continue;
                    }
                }
            }
            transitions += 1;
            self.metrics.analysis_transitions += 1;
            let Some(consumption) = consumption else {
                continue;
            };
            self.executed_functions.insert(current.function.uid);
            self.warn_if_running_after_failure(
                structure, &current.function, &consumption.consumed_pool, &mut reported_after_failure,
            );
            let binding = self.bind(&current.function, consumption);
            self.report_zip_size_mismatch(structure, &current.function, &binding);
            let successors = self.fire(
                &context, &current.function, &node, binding,
                &mut reported_blocked,
            );
            for successor in successors {
                self.function_branches
                    .entry((current.function.uid, successor.branch_index))
                    .or_default()
                    .insert(successor.function.uid);
                pending.push_back(PendingExecution {
                    function: successor.function,
                    pool: successor.pool,
                    history: path_history.clone(),
                });
                self.metrics.max_pending_executions =
                    self.metrics.max_pending_executions.max(pending.len());
            }
        }

        for function in &loop_closures {
            self.diagnostics.push(function_diagnostic(
                structure,
                function.uid,
                format!(
                    "Loop: execution returns to '{}' in an identical state; it was explored once, \
                     and this path may not terminate.",
                    function.name
                ),
                DiagnosticSeverity::WARNING,
            )
            .with_code(DiagnosticCode::Loop)
            .with_help(
                "If the repetition is intended (a retry, a conversation), nothing to do. \
                 Otherwise make one of the outputs in the loop lead somewhere else.",
            ));
        }

        // Only a complete exploration can say that a function never runs.
        if pending.is_empty() && !reached_limit {
            let mut unreachable: Vec<&Arc<Function>> = structure.catalog.values()
                .filter(|function| function.uid != entry.uid)
                .filter(|function| !self.executed_functions.contains(&function.uid))
                .filter(|function| !self.diagnostics.iter().any(|diagnostic|
                    diagnostic.code == Some(DiagnosticCode::Blocked)
                        && diagnostic.span == structure.symbol_table.get(&function.uid)
                            .map(|meta| meta.definition_span)))
                .collect();
            unreachable.sort_by(|left, right| left.name.cmp(&right.name));
            for function in unreachable {
                self.diagnostics.push(function_diagnostic(
                    structure,
                    function.uid,
                    format!("Unreachable: '{}' never runs in this design.", function.name),
                    DiagnosticSeverity::WARNING,
                )
                .with_code(DiagnosticCode::Unreachable)
                .with_help(format!(
                    "Make sure something produces all of its inputs ({}), or remove it.",
                    function.consumes.iter().map(|token| format!("'{}'", token.kind.name()))
                        .collect::<Vec<_>>().join(", ")
                )));
            }
        }

        let budget_exceeded = self.expansion_groups.iter().any(|group|
            group.status == ExpansionPlanningStatus::BudgetExceeded);
        if reached_limit || !pending.is_empty() || budget_exceeded {
            self.status = FlowStatus::Incomplete;
            let reason = if budget_exceeded {
                format!("logical invocation enumeration reached its {} record budget", self.max_expanded_invocations)
            } else {
                format!("analysis reached its {} transition budget", self.max_transitions)
            };
            self.diagnostics.push(function_diagnostic(
                structure,
                entry.uid,
                format!(
                    "Analysis incomplete: {}; this is not evidence of termination.",
                    reason
                ),
                DiagnosticSeverity::WARNING,
            )
            .with_code(DiagnosticCode::Incomplete)
            .with_help(
                "The design branches or expands more than the analysis budget allows; \
                 results for what was explored are still valid.",
            ));
        } else if self.diagnostics.iter().any(|d| d.severity == DiagnosticSeverity::ERROR) {
            self.status = FlowStatus::Blocked;
        }

        let mut has_terminal_flow = false;
        let mut has_error_flow = false;
        for pool in &self.pools {
            let leftovers = pool.get_leftover_tokens();
            for token in leftovers.variables.into_iter().chain(leftovers.constants) {
                if let Some(origin) = pool.token_to_origin_node.get(&token.uid) {
                    has_terminal_flow = true;
                    self.edges.push(Edge {
                        from_node_uid: origin.uid,
                        to_node_uid: final_node.uid,
                        token,
                        relation: EdgeRelation::TerminalFlow,
                    });
                }
            }
            for error in leftovers.errors {
                if let Some(origin) = pool.token_to_origin_node.get(&error.uid) {
                    has_error_flow = true;
                    self.edges.push(Edge {
                        from_node_uid: origin.uid,
                        to_node_uid: fatal_node.uid,
                        token: error.clone(),
                        relation: EdgeRelation::ErrorFlow,
                    });
                    if reported_errors.insert((error.kind.uid(), origin.function.uid)) {
                        if let Some(meta) = structure.symbol_table.get(&origin.function.uid) {
                            self.diagnostics.push(
                                DiagnosticWithContext::new(
                                    meta.definition_span.file_id,
                                    Some(meta.definition_span),
                                    format!(
                                        "Unhandled Error: '{}' is produced by '{}' but never consumed (rescued).",
                                        error.kind.name(), origin.function.name
                                    ),
                                    DiagnosticSeverity::WARNING,
                                )
                                .with_code(DiagnosticCode::UnhandledError)
                                .with_help(format!(
                                    "Add a function that takes '{}' as an input to handle it.",
                                    error.kind.name()
                                ))
                                .with_fixes(handler_stub(structure, &origin.function, error.kind.name())),
                            );
                        }
                    }
                }
            }
        }

        if has_terminal_flow {
            self.nodes.push(final_node);
        }
        if has_error_flow {
            self.nodes.push(fatal_node);
        }
        self.cost = Some(self.cost_report(structure, entry.uid));
        self.use_cases = self.use_case_list(structure, entry.uid);
        self.finish_graph()
    }

    /// Bounds the applications of functions, per program and per output branch.
    fn use_case_list(&self, structure: &ProgramStructure, entry_uid: u32) -> Vec<GraphUseCase> {
        let functions: HashMap<u32, &Arc<Function>> = structure.catalog.values()
            .map(|function| (function.uid, function))
            .collect();
        usecases::shortest_paths(&self.function_branches, &self.executed_functions, entry_uid).into_iter()
            .filter_map(|path| {
                let last = functions.get(path.functions.last()?)?;
                let produced = path.branch_index
                    .and_then(|index| last.produces.get(index))
                    .map(Vec::as_slice)
                    .unwrap_or_default();
                Some(GraphUseCase {
                    steps: path.functions.iter()
                        .filter_map(|uid| functions.get(uid).map(|function| function.name.clone()))
                        .collect(),
                    final_branch_index: path.branch_index,
                    outputs: produced.iter().map(|token| token.kind.name().to_string()).collect(),
                    is_failure: produced.iter().any(|token| matches!(token.kind, Kind::Error(_))),
                })
            })
            .collect()
    }

    /// What the cost analysis works on: each function's applications as a polynomial in the
    /// collection sizes, and the functions that can follow each output branch. The second
    /// value names the functions counted as one application because their inputs are ambiguous.
    pub(crate) fn cost_graph(&self, structure: &ProgramStructure) -> (CostGraph, Vec<String>) {
        let mut unresolved_functions = Vec::new();
        let applications = structure.catalog.values().map(|function| {
            let invocations = self.metrics.expansion_estimates.iter()
                .find(|estimate| estimate.consumer_uid == function.uid)
                .map(|estimate| estimate.invocations.clone());
            let polynomial = match invocations {
                Some(None) => {
                    unresolved_functions.push(function.name.clone());
                    Polynomial::one()
                }
                Some(Some(polynomial)) => polynomial,
                None => Polynomial::one(),
            };
            (function.uid, polynomial)
        }).collect();
        unresolved_functions.sort();
        (CostGraph { applications, branches: self.function_branches.clone() }, unresolved_functions)
    }

    fn cost_report(&self, structure: &ProgramStructure, entry_uid: u32) -> GraphCost {
        let (graph, unresolved_functions) = self.cost_graph(structure);
        let report = cost::analyze(&graph, entry_uid);

        let names: HashMap<Symbol, &str> = self.metrics.size_variables.iter()
            .map(|variable| (variable.symbol, variable.name.as_str()))
            .collect();
        let symbol_name = |symbol: Symbol| names.get(&symbol).copied().unwrap_or("n").to_string();
        let function_name = |uid: u32| structure.catalog.values()
            .find(|function| function.uid == uid)
            .map(|function| function.name.clone())
            .unwrap_or_default();
        let bound = |cost: &Cost| match cost {
            Cost::Bounded(polynomial) => GraphCostBound {
                applications: polynomial.big_o().render(&symbol_name),
                loop_functions: Vec::new(),
            },
            Cost::Unbounded { loop_functions } => GraphCostBound {
                applications: "unbounded".to_string(),
                loop_functions: loop_functions.iter().map(|uid| function_name(*uid)).collect(),
            },
        };

        let mut size_variables: Vec<GraphSizeVariable> = self.metrics.size_variables.iter()
            .map(|variable| GraphSizeVariable {
                name: variable.name.clone(),
                producer: variable.producer.clone(),
                artifact: variable.artifact.clone(),
                producer_uid: variable.source.producer_uid,
                branch_index: variable.source.branch_index,
                artifact_uid: variable.source.artifact_uid,
            })
            .collect();
        size_variables.sort_by(|left, right| left.name.cmp(&right.name));
        let mut branches: Vec<GraphBranchCost> = report.branches.iter()
            .map(|((function_uid, branch_index), cost)| GraphBranchCost {
                function_uid: *function_uid,
                function_name: function_name(*function_uid),
                branch_index: *branch_index,
                bound: bound(cost),
            })
            .collect();
        branches.sort_by(|left, right|
            (&left.function_name, left.branch_index).cmp(&(&right.function_name, right.branch_index)));

        GraphCost {
            size_variables,
            program: bound(&report.program),
            branches,
            unresolved_functions,
        }
    }

    /// Warns about functions that expand over several collections and do not say how
    /// they combine; the separate inputs are read as a product.
    fn warn_about_implicit_products(&mut self, structure: &ProgramStructure) {
        let mut estimates: Vec<&ExpansionEstimate> = self.metrics.expansion_estimates.iter().collect();
        estimates.sort_by_key(|estimate| estimate.consumer_uid);
        for estimate in estimates {
            let Some(function) = structure.catalog.values()
                .find(|function| function.uid == estimate.consumer_uid)
            else {
                continue;
            };
            let expanding_items = top_level_items(&function.expansion, function.consumes.len())
                .iter()
                .filter(|item| item.inputs().iter().any(|input| estimate.input_indices.contains(input)))
                .count();
            if expanding_items < 2 {
                continue;
            }
            let mut diagnostic = function_diagnostic(
                structure,
                function.uid,
                format!(
                    "Implicit product: '{}' expands over {} collections that nothing combines; \
                     say whether each member is used with every member of the others or \
                     only with the member at its own position.",
                    function.name, expanding_items
                ),
                DiagnosticSeverity::ERROR,
            )
            .with_code(DiagnosticCode::ImplicitProduct)
            .with_help(
                "Join the inputs with `*` for every combination (members are reused) or `~` to \
                 pair them by position (equal sizes); parentheses group, as in `(A ~ B) * C`.",
            );
            let layout = structure.function_layouts.get(&function.uid);
            let every_input_expands = estimate.input_indices.len() == function.consumes.len();
            if let (Some(Some(inputs)), true, true) =
                (layout.map(|layout| layout.inputs), function.expansion.is_empty(), every_input_expands)
            {
                let names: Vec<&str> = function.consumes.iter().map(|token| token.kind.name()).collect();
                for (operator, title) in [("*", "Combine every pair (`*`)"), ("~", "Pair by position (`~`)")] {
                    diagnostic = diagnostic.with_fix(QuickFix {
                        title: format!("{title} in '{}'", function.name),
                        range: inputs,
                        text: names.join(&format!(" {operator} ")),
                    });
                }
            }
            self.diagnostics.push(diagnostic);
        }
    }

    /// Errors, once per function, when a `zip` function met collections of different sizes.
    fn report_zip_size_mismatch(
        &mut self,
        structure: &ProgramStructure,
        function: &Function,
        binding: &Binding,
    ) {
        let mismatched = binding.expansion_group.is_some_and(|id| {
            self.expansion_groups.iter().rev()
                .find(|group| group.id == id)
                .is_some_and(|group| group.status == ExpansionPlanningStatus::SizeMismatch)
        });
        if !mismatched || self.diagnostics.iter().any(|diagnostic|
            diagnostic.code == Some(DiagnosticCode::ZipSizeMismatch)
                && diagnostic.span == structure.symbol_table.get(&function.uid)
                    .map(|meta| meta.definition_span))
        {
            return;
        }
        self.diagnostics.push(function_diagnostic(
            structure,
            function.uid,
            format!(
                "Zip size mismatch: '{}' pairs its collections by position, but they have different sizes.",
                function.name
            ),
            DiagnosticSeverity::ERROR,
        )
        .with_code(DiagnosticCode::ZipSizeMismatch)
        .with_help("Give the collections the same size, or use `product` to combine every pair."));
    }

    /// Errors when two eligible successors need the same non-constant artifact and
    /// the pool holds too few occurrences for both. A token is consumed once, so a
    /// choice belongs in alternative output branches.
    fn report_conflicts(
        &mut self,
        structure: &ProgramStructure,
        pool: &TokenPool,
        successors: &[Arc<Function>],
    ) {
        let available = |kind: u32| {
            pool.variables.iter().chain(&pool.errors)
                .filter(|token| token.kind.uid() == kind)
                .count()
        };
        let needed = |function: &Function, kind: u32| {
            function.consumes.iter().filter(|token| token.kind.uid() == kind).count()
        };
        // The successors fire in order, so a function clashes when the earlier ones took
        // so much of a kind that too little is left for it (`Semantics/Consume.lean`).
        let mut checked = HashSet::new();
        for token in successors.iter().flat_map(|function| &function.consumes) {
            let kind = token.kind.uid();
            if matches!(token.kind, Kind::Constant(_)) || !checked.insert(kind) {
                continue;
            }
            let mut taken = 0;
            let mut first_consumer: Option<&Arc<Function>> = None;
            for function in successors {
                let need = needed(function, kind);
                if need == 0 {
                    continue;
                }
                match first_consumer {
                    None => first_consumer = Some(function),
                    Some(first) => {
                        if taken + need > available(kind)
                            && self.reported_conflicts.insert((first.uid, function.uid, kind))
                        {
                            self.diagnostics.push(function_diagnostic(
                                structure,
                                first.uid,
                                format!(
                                    "Conflict: '{}' and '{}' both take '{}', which is consumed once.",
                                    first.name, function.name, token.kind.name()
                                ),
                                DiagnosticSeverity::ERROR,
                            )
                            .with_code(DiagnosticCode::Conflict)
                            .with_help(format!(
                                "Write the choice as alternative outputs (`> ...` and `| ...`) of the \
                                 function that produces '{}', or have it output '{}' twice.",
                                token.kind.name(), token.kind.name()
                            )));
                        }
                    }
                }
                taken += need;
            }
        }
    }

    /// Warns once per function and error when `function` runs while an error it
    /// does not take is still unhandled in `pool`, the state after its own inputs
    /// were consumed. The entry point runs before anything can fail.
    fn warn_if_running_after_failure(
        &mut self,
        structure: &ProgramStructure,
        function: &Function,
        pool: &TokenPool,
        reported: &mut HashSet<(u32, u32)>,
    ) {
        for error in &pool.errors {
            if !reported.insert((function.uid, error.kind.uid())) {
                continue;
            }
            self.diagnostics.push(function_diagnostic(
                structure,
                function.uid,
                format!(
                    "Runs after failure: '{}' can run on a path where '{}' is still unhandled, \
                     and it does not take it.",
                    function.name, error.kind.name()
                ),
                DiagnosticSeverity::WARNING,
            )
            .with_code(DiagnosticCode::RunsAfterFailure)
            .with_help(format!(
                "If '{}' should stop here, give '{}' an input only the success path produces. \
                 If it should react, add '{}' to its inputs.",
                error.kind.name(), function.name, error.kind.name()
            )));
        }
    }

    /// Matches and consumes `function`'s inputs from `pool`.
    ///
    /// Returns `None` when an input is missing; the blocked path is then recorded.
    fn consume(
        &mut self,
        context: &StepContext,
        function: &Arc<Function>,
        pool: TokenPool,
        node: &Arc<Node>,
        reported_blocked: &mut HashSet<u32>,
    ) -> Option<Consumption> {
        let mut consumed_pool = pool;
        let (consumed_edges, expansion_group, matched_inputs) = match consumed_pool.try_to_consume(
            function.consumes.clone(), node.clone(),
        ) {
            Consumed::AllTokens { edges, expansion_sources, matched_inputs } => {
                let group = if expansion_sources.is_empty() {
                    None
                } else {
                    Some(ExpansionGroupId(self.expansion_groups.len() as u64))
                };
                (edges, group, matched_inputs)
            },
            Consumed::SomeTokens(missing) => {
                if reported_blocked.insert(function.uid) {
                    self.diagnostics.push(blocked_error(context.structure, function, &missing, true));
                }
                self.pools.push(consumed_pool);
                return None;
            }
        };
        self.edges.extend(consumed_edges);
        Some(Consumption { consumed_pool, expansion_group, matched_inputs })
    }

    /// Records the logical application (and expansion group) of a consumed execution.
    fn bind(&mut self, function: &Arc<Function>, consumption: Consumption) -> Binding {
        let Consumption { consumed_pool, expansion_group, matched_inputs } = consumption;
        let (application_id, expanded_size, group_status) = self.derive_logical_invocations(
            function,
            &consumed_pool,
            &matched_inputs,
            expansion_group,
        );

        if let (Some(group_id), Some(status)) = (expansion_group, group_status) {
            let input_collections = matched_inputs.iter()
                .filter(|input| input.required_cardinality == Cardinality::Unitary
                    && input.token.cardinality == Cardinality::Collection)
                .filter_map(|input| consumed_pool.collection_provenance(input.token.uid)
                    .map(|collection| collection.id))
                .collect();
            self.expansion_groups.push(ExpansionGroup {
                id: group_id,
                function_uid: function.uid,
                input_collections,
                planned_invocations: expanded_size,
                status,
            });
        }

        Binding { consumed_pool, application_id, expanded_size, expansion_group }
    }

    /// Produces the output branches of a bound function.
    ///
    /// Returns the executions that continue from each enabled branch. Paths that
    /// end here are recorded in `self.pools`.
    fn fire(
        &mut self,
        context: &StepContext,
        function: &Arc<Function>,
        node: &Arc<Node>,
        binding: Binding,
        reported_blocked: &mut HashSet<u32>,
    ) -> Vec<Successor> {
        let Binding { consumed_pool, application_id, expanded_size, expansion_group } = binding;
        let mut next_executions = Vec::new();

        if function.produces.is_empty() {
            self.pools.push(consumed_pool);
            return next_executions;
        }

        for (branch_index, outputs) in function.produces.iter().enumerate() {
            self.function_branches.entry((function.uid, branch_index)).or_default();
            let mut branch_pool = consumed_pool.clone();
            if branch_pool.produce(
                outputs.clone(),
                node.clone(),
                branch_index,
                application_id,
                expansion_group,
                expanded_size,
                &self.collection_cardinalities,
                &mut self.next_collection_instance_id,
            ).is_err() {
                self.status = FlowStatus::Incomplete;
                self.diagnostics.push(function_diagnostic(
                    context.structure,
                    function.uid,
                    "Analysis incomplete: collection identity space exhausted.".to_string(),
                    DiagnosticSeverity::WARNING,
                ));
            }
            self.metrics.abstract_token_occurrences_produced += outputs.len();

            if let Some(target) = function.branch_next.get(&branch_index) {
                match context.structure.catalog.get(&target.function_name) {
                    Some(next_function) => next_executions.push(Successor {
                        branch_index,
                        function: next_function.clone(),
                        pool: branch_pool,
                    }),
                    None => self.pools.push(branch_pool),
                }
                continue;
            }

            let mut candidate_uids = HashSet::new();
            let mut candidates = Vec::new();
            for output in outputs {
                if let Some(consumers) = context.consumers_by_kind.get(&output.kind.uid()) {
                    for candidate in consumers {
                        if candidate_uids.insert(candidate.uid) {
                            candidates.push(candidate.clone());
                        }
                    }
                }
            }
            candidates.sort_by_key(|candidate| candidate.uid);
            self.metrics.successor_candidates_probed += candidates.len();

            let mut successors = Vec::new();
            let mut blocked = Vec::new();
            for candidate in &candidates {
                let mut probe = branch_pool.clone();
                match probe.try_to_consume(
                    candidate.consumes.clone(),
                    context.nodes_by_uid[&candidate.uid].clone(),
                ) {
                    Consumed::AllTokens { .. } => successors.push(candidate.clone()),
                    Consumed::SomeTokens(missing) => blocked.push((candidate.clone(), missing)),
                }
            }

            self.report_conflicts(context.structure, &branch_pool, &successors);
            if !successors.is_empty() {
                for successor in successors {
                    next_executions.push(Successor {
                        branch_index,
                        function: successor,
                        pool: branch_pool.clone(),
                    });
                }
            } else {
                if let Some((blocked_function, missing)) = blocked.first() {
                    if reported_blocked.insert(blocked_function.uid) {
                        self.diagnostics.push(blocked_error(
                            context.structure, blocked_function, missing, false,
                        ));
                    }
                }
                self.pools.push(branch_pool);
            }
        }

        next_executions
    }

    fn derive_logical_invocations(
        &mut self,
        function: &Function,
        pool: &TokenPool,
        matched_inputs: &[MatchedInput],
        expansion_group: Option<ExpansionGroupId>,
    ) -> (Option<LogicalInvocationId>, Option<usize>, Option<ExpansionPlanningStatus>) {
        let mut ordinary_inputs = Vec::new();
        let mut dimensions = Vec::new();
        let mut sizes = Vec::new();
        let mut unresolved = false;

        for matched in matched_inputs {
            let occurrence = ArtifactOccurrenceId(u64::from(matched.token.uid));
            if matched.required_cardinality == Cardinality::Unitary
                && matched.token.cardinality == Cardinality::Collection
            {
                let Some(collection) = pool.collection_provenance(matched.token.uid) else {
                    unresolved = true;
                    continue;
                };
                let (Some(source), Some(size)) = (collection.source, collection.size) else {
                    unresolved = true;
                    continue;
                };
                dimensions.push((
                    matched.input_index,
                    collection.id,
                    collection.producer,
                    source,
                    size,
                ));
                sizes.push(size);
            } else if matched.required_cardinality == Cardinality::Collection
                && matched.token.cardinality == Cardinality::Collection
            {
                let collection_id = pool.collection_provenance(matched.token.uid)
                    .map(|collection| collection.id)
                    .unwrap_or(CollectionInstanceId(u64::from(matched.token.uid)));
                ordinary_inputs.push(InputBinding::Collection {
                    input_index: matched.input_index,
                    collection: collection_id,
                });
            } else {
                ordinary_inputs.push(InputBinding::Occurrence {
                    input_index: matched.input_index,
                    occurrence,
                });
            }
        }

        if let Some(group_id) = expansion_group {
            if unresolved || dimensions.len() != matched_inputs.iter()
                .filter(|input| input.required_cardinality == Cardinality::Unitary
                    && input.token.cardinality == Cardinality::Collection)
                .count()
            {
                return (None, None, Some(ExpansionPlanningStatus::UnknownCardinality));
            }

            let expanding: BTreeSet<usize> =
                dimensions.iter().map(|(input_index, ..)| *input_index).collect();
            let size_of: HashMap<usize, usize> = dimensions.iter()
                .map(|(input_index, .., size)| (*input_index, *size))
                .collect();
            let shape = normalize(
                &top_level_items(&function.expansion, function.consumes.len()),
                &expanding,
            );
            let counted = match &shape {
                Some(shape) => shape.count(&|index| size_of[&index]),
                None => Ok(1),
            };
            let count = match counted {
                Ok(count) => count,
                Err(CombinationError::Overflow) =>
                    return (None, None, Some(ExpansionPlanningStatus::Overflow)),
                Err(CombinationError::SizeMismatch) =>
                    return (None, None, Some(ExpansionPlanningStatus::SizeMismatch)),
            };
            let remaining_budget = self.max_expanded_invocations
                .saturating_sub(self.metrics.expanded_invocations_derived);
            if count > remaining_budget {
                return (None, Some(count), Some(ExpansionPlanningStatus::BudgetExceeded));
            }

            let mut collection_inputs = Vec::with_capacity(dimensions.len());
            for (input_index, collection_id, producer, source, size) in dimensions {
                let mut members = Vec::new();
                if count > 0 {
                    for index in 0..size {
                        let Some(occurrence) = collection_member_occurrence_id(collection_id, index) else {
                            return (None, None, Some(ExpansionPlanningStatus::Overflow));
                        };
                        members.push(occurrence);
                    }
                }
                collection_inputs.push(CollectionInput {
                    input_index,
                    collection: CollectionInstance {
                        id: collection_id,
                        producer,
                        producer_function_uid: source.producer_uid,
                        branch_index: source.branch_index,
                        artifact_uid: source.artifact_uid,
                        members,
                    },
                });
            }

            let start_id = LogicalInvocationId(self.next_logical_invocation_id);
            let Some(next_id) = start_id.0.checked_add(count as u64) else {
                return (None, Some(count), Some(ExpansionPlanningStatus::Overflow));
            };
            let planner = match InvocationPlanner::new(
                start_id,
                function.uid,
                shape,
                Some(group_id),
                ordinary_inputs,
                collection_inputs,
            ) {
                Ok(planner) => planner,
                Err(_) => return (None, Some(count), Some(ExpansionPlanningStatus::InvalidBindings)),
            };
            self.logical_invocations.extend(planner);
            self.next_logical_invocation_id = next_id;
            self.metrics.logical_invocations_derived += count;
            self.metrics.expanded_invocations_derived += count;
            (None, Some(count), Some(ExpansionPlanningStatus::Exact))
        } else {
            let start_id = LogicalInvocationId(self.next_logical_invocation_id);
            let Some(next_id) = start_id.0.checked_add(1) else {
                return (None, None, None);
            };
            let planner = match InvocationPlanner::new(
                start_id,
                function.uid,
                None,
                None,
                ordinary_inputs,
                Vec::new(),
            ) {
                Ok(planner) => planner,
                Err(_) => return (None, None, None),
            };
            self.logical_invocations.extend(planner);
            self.next_logical_invocation_id = next_id;
            self.metrics.logical_invocations_derived += 1;
            (Some(start_id), None, None)
        }
    }

    fn finish_graph(&mut self) -> Graph {
        if self.deduplicate_edges {
            let mut seen = HashSet::new();
            self.edges.retain(|edge| {
                seen.insert((
                    edge.from_node_uid,
                    edge.to_node_uid,
                    edge.token.uid,
                    edge.relation.clone(),
                ))
            });
        }
        Graph {
            nodes: self.nodes.iter().map(|node| (**node).clone()).collect(),
            edges: self.edges.clone(),
            logical_invocations: self.logical_invocations.clone(),
            expansion_groups: self.expansion_groups.clone(),
            cost: self.cost.clone(),
            use_cases: self.use_cases.clone(),
            complexity: Some(GraphComplexity {
                static_function_nodes: self.metrics.static_nodes,
                static_dependency_edges: self.metrics.static_edges,
                max_static_out_degree: self.metrics.max_static_out_degree,
                input_contract_slots_indexed: self.metrics.input_contract_slots_indexed,
                output_contract_slots_indexed: self.metrics.output_contract_slots_indexed,
                successor_candidates_probed: self.metrics.successor_candidates_probed,
                analysis_transitions: self.metrics.analysis_transitions,
                abstract_token_occurrences_produced:
                    self.metrics.abstract_token_occurrences_produced,
                max_pending_executions: self.metrics.max_pending_executions,
                paths_merged: self.metrics.paths_merged,
                logical_invocations_derived: self.metrics.logical_invocations_derived,
                expanded_invocations_derived: self.metrics.expanded_invocations_derived,
                estimated_expansion_combinations:
                    self.metrics.estimated_expansion_combinations,
                expansion_estimates: self.metrics.expansion_estimates.iter()
                    .map(|estimate| GraphExpansionEstimate {
                        consumer_uid: estimate.consumer_uid,
                        input_artifact_uids: estimate.input_artifact_uids.clone(),
                        source_candidate_counts: estimate.source_candidates.iter()
                            .map(Vec::len)
                            .collect(),
                        cardinalities: estimate.cardinalities.clone(),
                        has_repeated_artifact_dimensions: estimate.has_repeated_artifact_dimensions,
                        combinations: estimate.combinations,
                        resolution: estimate.resolution,
                    })
                    .collect(),
            }),
        }
    }
}
