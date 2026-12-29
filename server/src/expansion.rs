//! Static estimates of how many times each function is applied.

use crate::cost::{EvalError, Polynomial, Symbol};
use crate::engine::CollectionSource;
use crate::models::*;
use std::collections::HashMap;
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

pub fn estimate_collection_expansions(
    functions: &[Arc<Function>],
    cardinalities: &HashMap<CollectionSource, usize>,
) -> (Vec<ExpansionEstimate>, Vec<SizeVariable>) {
    let mut sources_by_artifact: HashMap<u32, Vec<CollectionSource>> = HashMap::new();
    for producer in functions {
        for (branch_index, branch) in producer.produces.iter().enumerate() {
            for output in branch {
                if output.cardinality == Cardinality::Collection {
                    sources_by_artifact
                        .entry(output.kind.uid())
                        .or_default()
                        .push(CollectionSource {
                            producer_uid: producer.uid,
                            branch_index,
                            artifact_uid: output.kind.uid(),
                        });
                }
            }
        }
    }
    for sources in sources_by_artifact.values_mut() {
        sources.sort_by_key(|source|
            (source.producer_uid, source.branch_index, source.artifact_uid)
        );
        sources.dedup();
    }
    // One size symbol per collection source, numbered in a stable order.
    let mut all_sources: Vec<CollectionSource> =
        sources_by_artifact.values().flatten().copied().collect();
    all_sources.sort_by_key(|source|
        (source.producer_uid, source.branch_index, source.artifact_uid)
    );
    let symbols: HashMap<CollectionSource, Symbol> = all_sources.iter()
        .enumerate()
        .map(|(index, source)| (*source, index as Symbol))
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
    let described: Vec<(CollectionSource, String, String)> = all_sources.iter()
        .map(|source| (
            *source,
            names_by_uid.get(&source.producer_uid).copied().unwrap_or("").to_string(),
            artifact_names.get(&source.artifact_uid).cloned().unwrap_or_default(),
        ))
        .collect();
    let size_variables: Vec<SizeVariable> = all_sources.iter()
        .zip(size_variable_names(&described))
        .map(|(source, name)| SizeVariable { symbol: symbols[source], source: *source, name })
        .collect();
    let sizes: HashMap<Symbol, usize> = cardinalities.iter()
        .filter_map(|(source, size)| symbols.get(source).map(|symbol| (*symbol, *size)))
        .collect();

    let estimates = functions.iter().filter_map(|consumer| {
        let mut input_artifact_uids = Vec::new();
        let mut source_candidates = Vec::new();
        let mut has_repeated_artifact_dimensions = false;

        for requirement in &consumer.consumes {
            if requirement.cardinality != Cardinality::Unitary {
                continue;
            }

            if let Some(candidates) = sources_by_artifact.get(&requirement.kind.uid()) {
                if !candidates.is_empty() {
                    if input_artifact_uids.contains(&requirement.kind.uid()) {
                        has_repeated_artifact_dimensions = true;
                    }
                    input_artifact_uids.push(requirement.kind.uid());
                    source_candidates.push(candidates.clone());
                }
            }
        }

        if source_candidates.is_empty() {
            return None;
        }

        let resolved_cardinalities: Vec<Option<usize>> = source_candidates.iter()
            .map(|candidates| {
                if candidates.len() == 1 {
                    cardinalities.get(&candidates[0]).copied()
                } else {
                    None
                }
            })
            .collect();
        let has_ambiguous_sources = source_candidates.iter()
            .any(|candidates| candidates.len() != 1);

        let invocations = if has_ambiguous_sources || has_repeated_artifact_dimensions {
            None
        } else {
            Some(source_candidates.iter().fold(Polynomial::one(), |product, candidates| {
                product.mul(&Polynomial::symbol(symbols[&candidates[0]]))
            }))
        };
        let (resolution, combinations) = match &invocations {
            _ if has_ambiguous_sources => (ExpansionResolution::AmbiguousSources, None),
            _ if has_repeated_artifact_dimensions => (ExpansionResolution::RepeatedInput, None),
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
            input_artifact_uids,
            source_candidates,
            cardinalities: resolved_cardinalities,
            has_repeated_artifact_dimensions,
            invocations,
            combinations,
            resolution,
        })
    }).collect();
    (estimates, size_variables)
}

