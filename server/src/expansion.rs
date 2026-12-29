//! Static estimates of how many times each function is applied.

use crate::combine::{normalize, top_level_items, CombinationError, ExpansionExpr};
use crate::cost::{EvalError, Polynomial, Symbol};
use crate::engine::CollectionSource;
use crate::models::*;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::sync::Arc;

/// A symbolic estimate for one consumer's collection expansion.
///
/// Each input dimension lists possible collection-producing contracts. A
/// concrete product is reported only when every dimension has exactly one
/// source and the host supplied its cardinality.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExpansionEstimate {
    pub consumer_uid: u32,
    pub input_artifact_uids: Vec<u32>,
    /// Positions in the signature of the inputs that expand, parallel to `input_artifact_uids`.
    pub input_indices: Vec<usize>,
    pub source_candidates: Vec<Vec<CollectionSource>>,
    pub cardinalities: Vec<Option<usize>>,
    pub has_repeated_artifact_dimensions: bool,
    /// Applications of the consumer as a polynomial in collection sizes; `None`
    /// when a dimension is ambiguous or repeated.
    pub invocations: Option<Polynomial>,
    pub combinations: Option<usize>,
    pub resolution: ExpansionResolution,
}

/// A collection size, named for reports, that cost polynomials are expressed in.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SizeVariable {
    pub symbol: Symbol,
    pub source: CollectionSource,
    pub name: String,
    pub producer: String,
    pub artifact: String,
}

/// Names one size variable per collection source: `n_Artifact`, qualified by the
/// producer and then the branch only where that would be ambiguous.
fn size_variable_names(sources: &[(CollectionSource, String, String)]) -> Vec<String> {
    let count = |key: &dyn Fn(&(CollectionSource, String, String)) -> String, wanted: &str| {
        sources.iter().filter(|entry| key(entry) == wanted).count()
    };
    sources.iter().map(|entry| {
        let (source, producer, artifact) = entry;
        let base = format!("n_{artifact}");
        if count(&|other| format!("n_{}", other.2), &base) == 1 {
            return base;
        }
        let qualified = format!("n_{producer}_{artifact}");
        if count(&|other| format!("n_{}_{}", other.1, other.2), &qualified) == 1 {
            return qualified;
        }
        format!("{qualified}_{}", source.branch_index)
    }).collect()
}

/// The unitary inputs of a function that are fed by collections.
struct Dimensions {
    artifact_uids: Vec<u32>,
    input_indices: Vec<usize>,
    candidates: Vec<Vec<CollectionSource>>,
    has_repeated_artifacts: bool,
}

impl Dimensions {
    fn of(function: &Function, sources_by_artifact: &HashMap<u32, Vec<CollectionSource>>) -> Self {
        let mut dimensions = Self {
            artifact_uids: Vec::new(),
            input_indices: Vec::new(),
            candidates: Vec::new(),
            has_repeated_artifacts: false,
        };
        for (input_index, requirement) in function.consumes.iter().enumerate() {
            if requirement.cardinality != Cardinality::Unitary {
                continue;
            }
            let Some(candidates) = sources_by_artifact.get(&requirement.kind.uid()) else {
                continue;
            };
            if candidates.is_empty() {
                continue;
            }
            if dimensions.artifact_uids.contains(&requirement.kind.uid()) {
                dimensions.has_repeated_artifacts = true;
            }
            dimensions.artifact_uids.push(requirement.kind.uid());
            dimensions.input_indices.push(input_index);
            dimensions.candidates.push(candidates.clone());
        }
        dimensions
    }

    /// How the expanding inputs combine, as the signature writes it.
    fn shape(&self, function: &Function) -> Option<ExpansionExpr> {
        let expanding: BTreeSet<usize> = self.input_indices.iter().copied().collect();
        normalize(&top_level_items(&function.expansion, function.consumes.len()), &expanding)
    }

    /// Which dimension an input position belongs to.
    fn dimension_of(&self, input_index: usize) -> Option<usize> {
        self.input_indices.iter().position(|index| *index == input_index)
    }

    fn is_empty(&self) -> bool {
        self.candidates.is_empty()
    }

    fn has_ambiguous_sources(&self) -> bool {
        self.candidates.iter().any(|candidates| candidates.len() != 1)
    }
}

fn sort_sources(sources: &mut Vec<CollectionSource>) {
    sources.sort_by_key(|source| (source.producer_uid, source.branch_index, source.artifact_uid));
    sources.dedup();
}

/// Every collection an artifact can arrive in: declared `[X]` outputs, and the
/// unitary outputs of expanded functions, which the engine turns into collections.
///
/// Whether a function is expanded depends on the sources of its inputs, so the
/// sets are grown until nothing changes.
fn sources_by_artifact(
    functions: &[Arc<Function>],
    declared: &HashMap<u32, Vec<CollectionSource>>,
) -> HashMap<u32, Vec<CollectionSource>> {
    let mut expanded: HashSet<u32> = HashSet::new();
    loop {
        let mut by_artifact = declared.clone();
        for producer in functions.iter().filter(|function| expanded.contains(&function.uid)) {
            for (branch_index, branch) in producer.produces.iter().enumerate() {
                for output in branch.iter().filter(|output| output.cardinality == Cardinality::Unitary) {
                    by_artifact.entry(output.kind.uid()).or_default().push(CollectionSource {
                        producer_uid: producer.uid,
                        branch_index,
                        artifact_uid: output.kind.uid(),
                    });
                }
            }
        }
        by_artifact.values_mut().for_each(sort_sources);

        let now_expanded: HashSet<u32> = functions.iter()
            .filter(|function| !Dimensions::of(function, &by_artifact).is_empty())
            .map(|function| function.uid)
            .collect();
        if now_expanded == expanded {
            return by_artifact;
        }
        expanded = now_expanded;
    }
}

/// Applications of each function as a polynomial in the declared collection sizes.
struct Applications<'a> {
    functions: HashMap<u32, &'a Function>,
    sources_by_artifact: &'a HashMap<u32, Vec<CollectionSource>>,
    symbols: &'a HashMap<CollectionSource, Symbol>,
    memo: HashMap<u32, Option<Polynomial>>,
    visiting: HashSet<u32>,
}

impl Applications<'_> {
    /// `None` when a dimension is ambiguous or repeated, or the sources form a loop.
    fn of(&mut self, function_uid: u32) -> Option<Polynomial> {
        if let Some(known) = self.memo.get(&function_uid) {
            return known.clone();
        }
        if !self.visiting.insert(function_uid) {
            return None;
        }
        let function = self.functions.get(&function_uid).copied();
        let result = function.and_then(|function| {
            let dimensions = Dimensions::of(function, self.sources_by_artifact);
            if dimensions.has_repeated_artifacts || dimensions.has_ambiguous_sources() {
                return None;
            }
            let sizes: Vec<Polynomial> = dimensions.candidates.iter()
                .map(|candidates| self.size_of(candidates[0]))
                .collect::<Option<_>>()?;
            match dimensions.shape(function) {
                Some(shape) => shape.symbolic(&|index| {
                    dimensions.dimension_of(index).map(|dimension| sizes[dimension].clone())
                }),
                None => Some(Polynomial::one()),
            }
        });
        self.visiting.remove(&function_uid);
        self.memo.insert(function_uid, result.clone());
        result
    }

    /// A declared collection has its own size; a derived one has one member per
    /// application of its producer.
    fn size_of(&mut self, source: CollectionSource) -> Option<Polynomial> {
        match self.symbols.get(&source) {
            Some(symbol) => Some(Polynomial::symbol(*symbol)),
            None => self.of(source.producer_uid),
        }
    }
}

pub fn estimate_collection_expansions(
    functions: &[Arc<Function>],
    cardinalities: &HashMap<CollectionSource, usize>,
) -> (Vec<ExpansionEstimate>, Vec<SizeVariable>) {
    let mut declared: HashMap<u32, Vec<CollectionSource>> = HashMap::new();
    for producer in functions {
        for (branch_index, branch) in producer.produces.iter().enumerate() {
            for output in branch.iter().filter(|output| output.cardinality == Cardinality::Collection) {
                declared.entry(output.kind.uid()).or_default().push(CollectionSource {
                    producer_uid: producer.uid,
                    branch_index,
                    artifact_uid: output.kind.uid(),
                });
            }
        }
    }
    declared.values_mut().for_each(sort_sources);

    // One size symbol per declared collection source, numbered in a stable order.
    let mut declared_sources: Vec<CollectionSource> = declared.values().flatten().copied().collect();
    declared_sources.sort_by_key(|source|
        (source.producer_uid, source.branch_index, source.artifact_uid)
    );
    let symbols: HashMap<CollectionSource, Symbol> = declared_sources.iter()
        .enumerate()
        .map(|(index, source)| (*source, index as Symbol))
        .collect();
    let sizes: HashMap<Symbol, usize> = cardinalities.iter()
        .filter_map(|(source, size)| symbols.get(source).map(|symbol| (*symbol, *size)))
        .collect();

    let names_by_uid: HashMap<u32, &str> = functions.iter()
        .map(|function| (function.uid, function.name.as_str()))
        .collect();
    let mut artifact_names: HashMap<u32, String> = HashMap::new();
    for producer in functions {
        for output in producer.produces.iter().flatten() {
            artifact_names.insert(output.kind.uid(), output.kind.name().to_string());
        }
    }
    let described: Vec<(CollectionSource, String, String)> = declared_sources.iter()
        .map(|source| (
            *source,
            names_by_uid.get(&source.producer_uid).copied().unwrap_or("").to_string(),
            artifact_names.get(&source.artifact_uid).cloned().unwrap_or_default(),
        ))
        .collect();
    let size_variables: Vec<SizeVariable> = declared_sources.iter()
        .zip(size_variable_names(&described))
        .zip(&described)
        .map(|((source, name), (_, producer, artifact))| SizeVariable {
            symbol: symbols[source],
            source: *source,
            name,
            producer: producer.clone(),
            artifact: artifact.clone(),
        })
        .collect();

    let sources_by_artifact = sources_by_artifact(functions, &declared);
    let mut applications = Applications {
        functions: functions.iter().map(|function| (function.uid, function.as_ref())).collect(),
        sources_by_artifact: &sources_by_artifact,
        symbols: &symbols,
        memo: HashMap::new(),
        visiting: HashSet::new(),
    };

    let estimates = functions.iter().filter_map(|consumer| {
        let dimensions = Dimensions::of(consumer, &sources_by_artifact);
        if dimensions.is_empty() {
            return None;
        }

        let resolved_cardinalities: Vec<Option<usize>> = dimensions.candidates.iter()
            .map(|candidates| {
                if candidates.len() != 1 {
                    return None;
                }
                let size = applications.size_of(candidates[0])?;
                usize::try_from(size.evaluate(&sizes).ok()?).ok()
            })
            .collect();
        let has_ambiguous_sources = dimensions.has_ambiguous_sources();
        let invocations = applications.of(consumer.uid);

        let known_sizes: Option<Vec<usize>> = resolved_cardinalities.iter().copied().collect();
        let zip_mismatch = known_sizes.zip(dimensions.shape(consumer)).is_some_and(|(known, shape)| {
            shape.count(&|index| {
                dimensions.dimension_of(index).map_or(0, |dimension| known[dimension])
            }) == Err(CombinationError::SizeMismatch)
        });
        let (resolution, combinations) = match &invocations {
            _ if zip_mismatch => (ExpansionResolution::SizeMismatch, None),
            _ if has_ambiguous_sources => (ExpansionResolution::AmbiguousSources, None),
            _ if dimensions.has_repeated_artifacts => (ExpansionResolution::RepeatedInput, None),
            Some(count) => match count.evaluate(&sizes) {
                Ok(value) => match usize::try_from(value) {
                    Ok(value) => (ExpansionResolution::Exact, Some(value)),
                    Err(_) => (ExpansionResolution::Overflow, None),
                },
                Err(EvalError::UnknownSize) => (ExpansionResolution::UnknownCardinality, None),
                Err(EvalError::Overflow) => (ExpansionResolution::Overflow, None),
            },
            None => (ExpansionResolution::UnknownCardinality, None),
        };

        Some(ExpansionEstimate {
            consumer_uid: consumer.uid,
            input_artifact_uids: dimensions.artifact_uids,
            input_indices: dimensions.input_indices,
            source_candidates: dimensions.candidates,
            cardinalities: resolved_cardinalities,
            has_repeated_artifact_dimensions: dimensions.has_repeated_artifacts,
            invocations,
            combinations,
            resolution,
        })
    }).collect();
    (estimates, size_variables)
}
