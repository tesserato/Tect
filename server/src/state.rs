//! Keys that identify abstract execution states.

use crate::engine::TokenPool;
use crate::models::Cardinality;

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
        let token_key = |category: u8, token: &crate::models::Token| {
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
