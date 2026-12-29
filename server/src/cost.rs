//! Symbolic cost polynomials over collection-size symbols.
//!
//! A cost counts function applications as a polynomial in the sizes of input
//! collections. The module knows nothing about the engine: symbols are opaque
//! numbers, and names are supplied only when rendering.

use std::collections::{BTreeMap, HashMap};

/// An opaque collection-size variable.
pub type Symbol = u32;

/// Why a polynomial could not be evaluated to a number.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EvalError {
    /// A symbol has no supplied size.
    UnknownSize,
    /// The value exceeds the supported integer range.
    Overflow,
}

/// A product of size symbols with exponents. The empty monomial is 1.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct Monomial(BTreeMap<Symbol, u32>);

impl Monomial {
    pub fn symbol(symbol: Symbol) -> Self {
        Self(BTreeMap::from([(symbol, 1)]))
    }

    pub fn mul(&self, other: &Self) -> Self {
        let mut product = self.0.clone();
        for (symbol, exponent) in &other.0 {
            *product.entry(*symbol).or_insert(0) += exponent;
        }
        Self(product)
    }

    fn evaluate(&self, sizes: &HashMap<Symbol, usize>) -> Result<u128, EvalError> {
        let mut value = 1u128;
        for (symbol, exponent) in &self.0 {
            let size = *sizes.get(symbol).ok_or(EvalError::UnknownSize)? as u128;
            for _ in 0..*exponent {
                value = value.checked_mul(size).ok_or(EvalError::Overflow)?;
            }
        }
        Ok(value)
    }
}

/// A sum of monomials with positive integer coefficients. Zero is the empty sum.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Polynomial(BTreeMap<Monomial, u64>);

impl Polynomial {
    pub fn one() -> Self {
        Self(BTreeMap::from([(Monomial::default(), 1)]))
    }

    pub fn symbol(symbol: Symbol) -> Self {
        Self(BTreeMap::from([(Monomial::symbol(symbol), 1)]))
    }

    pub fn mul(&self, other: &Self) -> Self {
        let mut product = BTreeMap::new();
        for (left, left_coefficient) in &self.0 {
            for (right, right_coefficient) in &other.0 {
                let entry = product.entry(left.mul(right)).or_insert(0u64);
                *entry = entry.saturating_add(left_coefficient.saturating_mul(*right_coefficient));
            }
        }
        Self(product)
    }

    /// The value for the given sizes, or why it is unknown.
    pub fn evaluate(&self, sizes: &HashMap<Symbol, usize>) -> Result<u128, EvalError> {
        let mut total = 0u128;
        for (monomial, coefficient) in &self.0 {
            let term = monomial.evaluate(sizes)?
                .checked_mul(u128::from(*coefficient))
                .ok_or(EvalError::Overflow)?;
            total = total.checked_add(term).ok_or(EvalError::Overflow)?;
        }
        Ok(total)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const N: Symbol = 0;
    const M: Symbol = 1;

    fn sizes(pairs: &[(Symbol, usize)]) -> HashMap<Symbol, usize> {
        pairs.iter().copied().collect()
    }

    #[test]
    fn the_product_of_two_symbols_evaluates_to_the_product_of_their_sizes() {
        let cost = Polynomial::symbol(N).mul(&Polynomial::symbol(M));
        assert_eq!(cost.evaluate(&sizes(&[(N, 3), (M, 4)])), Ok(12));
    }

    #[test]
    fn repeating_a_symbol_raises_its_exponent() {
        let cost = Polynomial::symbol(N).mul(&Polynomial::symbol(N));
        assert_eq!(cost.evaluate(&sizes(&[(N, 5)])), Ok(25));
    }

    #[test]
    fn one_is_the_identity_of_multiplication() {
        let cost = Polynomial::symbol(N);
        assert_eq!(cost.mul(&Polynomial::one()), cost);
        assert_eq!(Polynomial::one().evaluate(&HashMap::new()), Ok(1));
    }

    #[test]
    fn a_missing_size_is_unknown_and_an_empty_polynomial_is_zero() {
        assert_eq!(Polynomial::symbol(N).evaluate(&HashMap::new()), Err(EvalError::UnknownSize));
        assert_eq!(Polynomial::default().evaluate(&HashMap::new()), Ok(0));
    }

    #[test]
    fn a_zero_size_makes_the_product_zero() {
        let cost = Polynomial::symbol(N).mul(&Polynomial::symbol(M));
        assert_eq!(cost.evaluate(&sizes(&[(N, 0), (M, 9)])), Ok(0));
    }

    #[test]
    fn overflow_is_reported_instead_of_wrapping() {
        let cost = Polynomial::symbol(N).mul(&Polynomial::symbol(N));
        assert_eq!(cost.evaluate(&sizes(&[(N, usize::MAX)])), Ok((usize::MAX as u128) * (usize::MAX as u128)));
        let cubed = cost.mul(&Polynomial::symbol(N)).mul(&Polynomial::symbol(N));
        assert_eq!(cubed.evaluate(&sizes(&[(N, usize::MAX)])), Err(EvalError::Overflow));
    }
}
