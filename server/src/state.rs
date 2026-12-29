//! Keys that identify abstract execution states.

use crate::engine::TokenPool;
use crate::models::{Cardinality, Token};

/// The part of a pool and function that decides what happens next.
///
/// Pool order is preserved: matching selects the first occurrence of an
/// artifact, and differing cardinalities can change expansion behavior.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct StateKey {
    function_uid: u32,
    /// (pool category, artifact UID, cardinality, constant-was-used)
    tokens: Vec<(u8, u32, u8, bool)>,
}

impl StateKey {
    pub fn new(pool: &TokenPool, function_uid: u32) -> Self {
        let token_key = |category: u8, token: &Token| {
            (
                category,
                token.kind.uid(),
                match token.cardinality {
                    Cardinality::Unitary => 0u8,
                    Cardinality::Collection => 1u8,
                },
                pool.constants_used.contains(&token.uid),
            )
        };
        let tokens = pool.variables.iter()
            .map(|token| token_key(0, token))
            .chain(pool.errors.iter().map(|token| token_key(1, token)))
            .chain(pool.constants.iter().map(|token| token_key(2, token)))
            .collect();
        Self { function_uid, tokens }
    }
}

/// Whether executions that reach equivalent states are explored once.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum MergePolicy {
    /// Explore every path; the reference behavior.
    None,
    /// Explore each exactly equivalent state once.
    #[default]
    Exact,
}

/// Identifies an execution after its inputs were consumed.
///
/// Two executions with the same key have the same successors and draw the same
/// edges: the function and the source pool decide matching and guards, and the
/// producers of the remaining tokens decide every later edge.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct MergeKey {
    source: StateKey,
    /// (producer node, producer branch) of each token left after consumption.
    remaining_origins: Vec<(u32, usize)>,
}

impl MergeKey {
    /// `None` when the source pool holds collections, whose per-path identities
    /// are not part of the key.
    pub fn new(source_pool: &TokenPool, consumed_pool: &TokenPool, function_uid: u32) -> Option<Self> {
        let has_collection = source_pool.variables.iter()
            .chain(&source_pool.errors)
            .chain(&source_pool.constants)
            .any(|token| token.cardinality == Cardinality::Collection);
        if has_collection {
            return None;
        }
        let remaining_origins = consumed_pool.variables.iter()
            .chain(&consumed_pool.errors)
            .chain(&consumed_pool.constants)
            .map(|token| (
                consumed_pool.token_to_origin_node.get(&token.uid).map_or(u32::MAX, |node| node.uid),
                consumed_pool.token_to_origin_branch.get(&token.uid).copied().unwrap_or(usize::MAX),
            ))
            .collect();
        Some(Self { source: StateKey::new(source_pool, function_uid), remaining_origins })
    }
}
