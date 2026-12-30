//! How collection inputs combine: `*` is every combination, `~` pairs by position.
//!
//! A pure module. It knows nothing of the engine; the grammar, the planner, the
//! estimator and the engine all use it, so the meaning of the operators lives here.

use crate::cost::Polynomial;
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

/// A combination of a function's inputs, as written in its signature.
///
/// Leaves are flat input positions: left to right, parentheses included.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ExpansionExpr {
    Input(usize),
    /// Every combination of the operands' members; members are reused.
    Product(Vec<ExpansionExpr>),
    /// Members paired by position; every operand must have the same size.
    Zip(Vec<ExpansionExpr>),
}

/// Why the applications of an expanded function could not be counted.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CombinationError {
    Overflow,
    SizeMismatch,
}

impl ExpansionExpr {
    /// The input positions in this expression, left to right.
    pub fn inputs(&self) -> Vec<usize> {
        match self {
            Self::Input(index) => vec![*index],
            Self::Product(operands) | Self::Zip(operands) => {
                operands.iter().flat_map(Self::inputs).collect()
            }
        }
    }

    /// Keeps only the inputs in `expanding`; a node left with one operand becomes
    /// that operand, and one left with none disappears.
    fn prune(&self, expanding: &BTreeSet<usize>) -> Option<Self> {
        match self {
            Self::Input(index) => expanding.contains(index).then(|| self.clone()),
            Self::Product(operands) => Self::rebuild(operands, expanding, Self::Product),
            Self::Zip(operands) => Self::rebuild(operands, expanding, Self::Zip),
        }
    }

    fn rebuild(
        operands: &[Self],
        expanding: &BTreeSet<usize>,
        make: fn(Vec<Self>) -> Self,
    ) -> Option<Self> {
        let mut kept: Vec<Self> = operands.iter().filter_map(|operand| operand.prune(expanding)).collect();
        match kept.len() {
            0 => None,
            1 => kept.pop(),
            _ => Some(make(kept)),
        }
    }

    /// The number of applications, given the size of each input's collection.
    pub fn count(&self, size: &dyn Fn(usize) -> usize) -> Result<usize, CombinationError> {
        match self {
            Self::Input(index) => Ok(size(*index)),
            Self::Product(operands) => operands.iter().try_fold(1usize, |product, operand| {
                product
                    .checked_mul(operand.count(size)?)
                    .ok_or(CombinationError::Overflow)
            }),
            Self::Zip(operands) => {
                let counts: Result<Vec<usize>, _> =
                    operands.iter().map(|operand| operand.count(size)).collect();
                let counts = counts?;
                match counts.split_first() {
                    None => Ok(1),
                    Some((first, rest)) if rest.iter().all(|count| count == first) => Ok(*first),
                    Some(_) => Err(CombinationError::SizeMismatch),
                }
            }
        }
    }

    /// The number of applications as a polynomial in collection sizes.
    ///
    /// A zip takes its first operand's size: the operands are required to be equal.
    pub fn symbolic(&self, size: &dyn Fn(usize) -> Option<Polynomial>) -> Option<Polynomial> {
        match self {
            Self::Input(index) => size(*index),
            Self::Product(operands) => operands.iter().try_fold(Polynomial::one(), |product, operand| {
                Some(product.mul(&operand.symbolic(size)?))
            }),
            Self::Zip(operands) => operands.first()?.symbolic(size),
        }
    }

    /// The members that application number `index` is applied to, as
    /// `(input position, member position)`. Lazy: no combination is stored.
    ///
    /// In a product the last operand varies fastest.
    pub fn at(&self, index: usize, size: &dyn Fn(usize) -> usize, out: &mut Vec<(usize, usize)>) {
        match self {
            Self::Input(input) => out.push((*input, index)),
            Self::Zip(operands) => {
                for operand in operands {
                    operand.at(index, size, out);
                }
            }
            Self::Product(operands) => {
                let counts: Vec<usize> = operands.iter()
                    .map(|operand| operand.count(size).unwrap_or(0).max(1))
                    .collect();
                let mut remainder = index;
                let mut positions = vec![0; operands.len()];
                for (slot, count) in positions.iter_mut().zip(&counts).rev() {
                    *slot = remainder % count;
                    remainder /= count;
                }
                for (operand, position) in operands.iter().zip(positions) {
                    operand.at(position, size, out);
                }
            }
        }
    }
}

/// Every input position of a signature as a top-level item: the written
/// expressions, and the remaining inputs on their own, in signature order.
pub fn top_level_items(written: &[ExpansionExpr], input_count: usize) -> Vec<ExpansionExpr> {
    let covered: BTreeSet<usize> = written.iter().flat_map(ExpansionExpr::inputs).collect();
    let mut items: Vec<(usize, ExpansionExpr)> = written.iter()
        .filter_map(|expr| Some((*expr.inputs().first()?, expr.clone())))
        .collect();
    items.extend((0..input_count)
        .filter(|index| !covered.contains(index))
        .map(|index| (index, ExpansionExpr::Input(index))));
    items.sort_by_key(|(position, _)| *position);
    items.into_iter().map(|(_, expr)| expr).collect()
}

/// The expression for the inputs that expand: top-level items combine as a
/// product, and inputs that do not expand are left out.
pub fn normalize(items: &[ExpansionExpr], expanding: &BTreeSet<usize>) -> Option<ExpansionExpr> {
    ExpansionExpr::Product(items.to_vec()).prune(expanding)
}

#[cfg(test)]
mod tests {
    // The vectors below are mirrored as `decide` examples, and the functions proved correct,
    // in `formalization/Tect/Refinement/Combine.lean`. Keep the two in step.
    use super::ExpansionExpr::{Input, Product, Zip};
    use super::*;

    fn sizes(values: &[usize]) -> impl Fn(usize) -> usize + '_ {
        move |index| values[index]
    }

    fn all(expr: &ExpansionExpr, values: &[usize]) -> Vec<Vec<(usize, usize)>> {
        let size = sizes(values);
        (0..expr.count(&size).unwrap())
            .map(|index| {
                let mut out = Vec::new();
                expr.at(index, &size, &mut out);
                out
            })
            .collect()
    }

    #[test]
    fn product_multiplies_and_zip_needs_equal_sizes() {
        let product = Product(vec![Input(0), Input(1)]);
        assert_eq!(product.count(&sizes(&[3, 4])), Ok(12));
        let zip = Zip(vec![Input(0), Input(1)]);
        assert_eq!(zip.count(&sizes(&[4, 4])), Ok(4));
        assert_eq!(zip.count(&sizes(&[3, 4])), Err(CombinationError::SizeMismatch));
        assert_eq!(zip.count(&sizes(&[0, 0])), Ok(0));
        assert_eq!(product.count(&sizes(&[0, 5])), Ok(0));
        assert_eq!(
            Product(vec![Input(0), Input(1)]).count(&sizes(&[usize::MAX, 2])),
            Err(CombinationError::Overflow)
        );
    }

    #[test]
    fn a_zipped_group_inside_a_product_counts_once_per_pair() {
        // (0 ~ 1) * 2 with sizes 3, 3, 4
        let expr = Product(vec![Zip(vec![Input(0), Input(1)]), Input(2)]);
        assert_eq!(expr.count(&sizes(&[3, 3, 4])), Ok(12));
        assert_eq!(
            Product(vec![Zip(vec![Input(0), Input(1)]), Input(2)]).count(&sizes(&[3, 4, 4])),
            Err(CombinationError::SizeMismatch)
        );
    }

    #[test]
    fn the_last_operand_of_a_product_varies_fastest() {
        let combinations = all(&Product(vec![Input(0), Input(1)]), &[2, 3]);
        let firsts: Vec<_> = combinations.iter().map(|c| (c[0].1, c[1].1)).collect();
        assert_eq!(firsts, [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)]);
    }

    #[test]
    fn zip_uses_the_same_position_in_every_operand() {
        let combinations = all(&Zip(vec![Input(0), Input(1)]), &[3, 3]);
        assert_eq!(combinations[2], [(0, 2), (1, 2)]);
    }

    #[test]
    fn nested_groups_enumerate_every_member_once() {
        let expr = Product(vec![Zip(vec![Input(0), Input(1)]), Input(2)]);
        let combinations = all(&expr, &[2, 2, 3]);
        assert_eq!(combinations.len(), 6);
        assert_eq!(combinations[4], [(0, 1), (1, 1), (2, 1)]);
        let distinct: BTreeSet<_> = combinations.iter().collect();
        assert_eq!(distinct.len(), 6);
    }

    #[test]
    fn inputs_that_do_not_expand_are_left_out_and_single_operands_collapse() {
        let items = top_level_items(&[Zip(vec![Input(0), Input(1)])], 4);
        assert_eq!(items, [Zip(vec![Input(0), Input(1)]), Input(2), Input(3)]);

        let expanding = BTreeSet::from([0, 1, 3]);
        assert_eq!(
            normalize(&items, &expanding),
            Some(Product(vec![Zip(vec![Input(0), Input(1)]), Input(3)]))
        );
        assert_eq!(normalize(&items, &BTreeSet::from([2])), Some(Input(2)));
        assert_eq!(normalize(&items, &BTreeSet::from([1, 2])), Some(Product(vec![Input(1), Input(2)])));
        assert_eq!(normalize(&items, &BTreeSet::new()), None);
    }

    #[test]
    fn symbolic_sizes_multiply_in_products_and_follow_the_first_zip_operand() {
        let size = |index: usize| Some(Polynomial::symbol(index as u32));
        let product = Product(vec![Zip(vec![Input(0), Input(1)]), Input(2)]);
        let rendered = product.symbolic(&size).unwrap().big_o().render(&|symbol| format!("n{symbol}"));
        assert_eq!(rendered, "O(n0*n2)");
        assert!(Product(vec![Input(0), Input(5)]).symbolic(&|index| {
            (index == 0).then(|| Polynomial::symbol(0))
        }).is_none());
    }
}
