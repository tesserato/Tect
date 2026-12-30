//! Symbolic cost polynomials over collection-size symbols.
//!
//! A cost counts function applications as a polynomial in the sizes of input
//! collections. The module knows nothing about the engine: symbols are opaque
//! numbers, and names are supplied only when rendering.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use num_bigint::BigUint;

/// An opaque collection-size variable.
pub type Symbol = u32;

/// Why a polynomial could not be evaluated to a number.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EvalError {
    /// A symbol has no supplied size.
    UnknownSize,
    /// The exact value does not fit in 128 bits.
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

    /// True when `self` grows at least as fast as `other` in every symbol.
    fn dominates(&self, other: &Self) -> bool {
        other.0.iter().all(|(symbol, exponent)|
            self.0.get(symbol).is_some_and(|own| own >= exponent))
    }

    fn degree(&self) -> u32 {
        self.0.values().sum()
    }

    fn render(&self, name: &dyn Fn(Symbol) -> String) -> String {
        if self.0.is_empty() {
            return "1".to_string();
        }
        let mut factors: Vec<(String, u32)> = self.0.iter()
            .map(|(symbol, exponent)| (name(*symbol), *exponent))
            .collect();
        factors.sort();
        factors.iter()
            .map(|(name, exponent)| match exponent {
                1 => name.clone(),
                _ => format!("{name}^{exponent}"),
            })
            .collect::<Vec<_>>()
            .join("*")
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
///
/// Coefficients are exact (arbitrary precision), so no operation saturates or wraps.
/// [`Polynomial::evaluate`] reports `Overflow` only when the exact value exceeds 128 bits.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Polynomial(BTreeMap<Monomial, BigUint>);

impl Polynomial {
    pub fn one() -> Self {
        Self(BTreeMap::from([(Monomial::default(), BigUint::from(1u8))]))
    }

    pub fn symbol(symbol: Symbol) -> Self {
        Self(BTreeMap::from([(Monomial::symbol(symbol), BigUint::from(1u8))]))
    }

    pub fn add(&self, other: &Self) -> Self {
        let mut sum = self.0.clone();
        for (monomial, coefficient) in &other.0 {
            *sum.entry(monomial.clone()).or_default() += coefficient;
        }
        Self(sum)
    }

    /// An upper bound of two alternatives: the larger coefficient of each term.
    pub fn max(&self, other: &Self) -> Self {
        let mut bound = self.0.clone();
        for (monomial, coefficient) in &other.0 {
            let entry = bound.entry(monomial.clone()).or_default();
            if *coefficient > *entry {
                entry.clone_from(coefficient);
            }
        }
        Self(bound)
    }

    /// The asymptotic growth: the terms no other term dominates, without coefficients.
    pub fn big_o(&self) -> BigO {
        let mut leading: Vec<Monomial> = Vec::new();
        for monomial in self.0.keys() {
            if self.0.keys().any(|other| other != monomial && other.dominates(monomial)) {
                continue;
            }
            leading.push(monomial.clone());
        }
        leading.sort_by(|left, right| right.degree().cmp(&left.degree()).then(left.cmp(right)));
        BigO(leading)
    }

    pub fn mul(&self, other: &Self) -> Self {
        let mut product = BTreeMap::new();
        for (left, left_coefficient) in &self.0 {
            for (right, right_coefficient) in &other.0 {
                *product.entry(left.mul(right)).or_default() += left_coefficient * right_coefficient;
            }
        }
        Self(product)
    }

    /// The value for the given sizes, or why it is unknown.
    pub fn evaluate(&self, sizes: &HashMap<Symbol, usize>) -> Result<u128, EvalError> {
        let mut total = 0u128;
        for (monomial, coefficient) in &self.0 {
            let size = monomial.evaluate(sizes)?;
            if size == 0 {
                continue;
            }
            let coefficient = u128::try_from(coefficient).map_err(|_| EvalError::Overflow)?;
            let term = size.checked_mul(coefficient).ok_or(EvalError::Overflow)?;
            total = total.checked_add(term).ok_or(EvalError::Overflow)?;
        }
        Ok(total)
    }
}

/// The leading terms of a polynomial, ordered from the fastest-growing.
///
/// A growth bound in the usual sense: it holds when every size is at least 1. A size of 0
/// can make the dropped constant terms matter (a program that applies one function and
/// then `n` more is `O(n)`, yet does 1 application when `n` is 0).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BigO(Vec<Monomial>);

impl BigO {
    /// Renders as `O(n*m + k)`; no applications at all renders as `0`.
    pub fn render(&self, name: &dyn Fn(Symbol) -> String) -> String {
        if self.0.is_empty() {
            return "0".to_string();
        }
        let terms: Vec<String> = self.0.iter().map(|monomial| monomial.render(name)).collect();
        format!("O({})", terms.join(" + "))
    }
}

/// Applications of each function and the branches that continue from it.
#[derive(Debug, Clone, Default)]
pub struct CostGraph {
    /// Applications of each function, as a polynomial in collection sizes.
    pub applications: BTreeMap<u32, Polynomial>,
    /// Functions that can follow each output branch of a function.
    pub branches: BTreeMap<(u32, usize), BTreeSet<u32>>,
}

/// A cost bound, or the loop that prevents one.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Cost {
    Bounded(Polynomial),
    /// Execution can pass through a loop, so the number of applications has no bound.
    Unbounded { loop_functions: Vec<u32> },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CostReport {
    /// Worst case over the alternative paths from the entry function.
    pub program: Cost,
    /// Worst case of everything that can happen after each output branch.
    pub branches: BTreeMap<(u32, usize), Cost>,
}

/// Costs everything reachable from `entry`.
///
/// Alternative output branches are bounded by their maximum; sequences, and the functions
/// that follow one branch, add. A function that can reach a loop has no bound.
pub fn analyze(graph: &CostGraph, entry: u32) -> CostReport {
    let successors = |function: u32| -> BTreeSet<u32> {
        graph.branches.range((function, 0)..=(function, usize::MAX))
            .flat_map(|(_, successors)| successors.iter().copied())
            .collect()
    };

    // Reachable functions, then their strongly connected components (Tarjan,
    // iterative). Components come out sinks first, which is the order needed.
    let mut reachable = BTreeSet::new();
    let mut stack = vec![entry];
    while let Some(function) = stack.pop() {
        if reachable.insert(function) {
            stack.extend(successors(function));
        }
    }

    let mut index_of: HashMap<u32, usize> = HashMap::new();
    let mut lowlink: HashMap<u32, usize> = HashMap::new();
    let mut on_stack: BTreeSet<u32> = BTreeSet::new();
    let mut component_stack: Vec<u32> = Vec::new();
    let mut components: Vec<Vec<u32>> = Vec::new();
    for &root in &reachable {
        if index_of.contains_key(&root) {
            continue;
        }
        let mut work: Vec<(u32, Vec<u32>)> = vec![(root, successors(root).into_iter().collect())];
        index_of.insert(root, index_of.len());
        lowlink.insert(root, index_of[&root]);
        component_stack.push(root);
        on_stack.insert(root);
        while let Some((function, pending)) = work.last_mut() {
            let function = *function;
            if let Some(next) = pending.pop() {
                if !index_of.contains_key(&next) {
                    let next_index = index_of.len();
                    index_of.insert(next, next_index);
                    lowlink.insert(next, next_index);
                    component_stack.push(next);
                    on_stack.insert(next);
                    work.push((next, successors(next).into_iter().collect()));
                } else if on_stack.contains(&next) {
                    let low = lowlink[&function].min(index_of[&next]);
                    lowlink.insert(function, low);
                }
            } else {
                work.pop();
                if let Some((parent, _)) = work.last() {
                    let low = lowlink[parent].min(lowlink[&function]);
                    lowlink.insert(*parent, low);
                }
                if lowlink[&function] == index_of[&function] {
                    let mut component = Vec::new();
                    while let Some(member) = component_stack.pop() {
                        on_stack.remove(&member);
                        component.push(member);
                        if member == function {
                            break;
                        }
                    }
                    component.sort_unstable();
                    components.push(component);
                }
            }
        }
    }

    let mut cost_of: HashMap<u32, Cost> = HashMap::new();
    for component in &components {
        let is_loop = component.len() > 1
            || successors(component[0]).contains(&component[0]);
        for &function in component {
            let cost = if is_loop {
                Cost::Unbounded { loop_functions: component.clone() }
            } else {
                let own = graph.applications.get(&function).cloned().unwrap_or_else(Polynomial::one);
                let after = worst_branch_cost(graph, function, &cost_of);
                add_costs(Cost::Bounded(own), after)
            };
            cost_of.insert(function, cost);
        }
    }

    let branches = reachable.iter()
        .flat_map(|&function| {
            graph.branches.range((function, 0)..=(function, usize::MAX)).map(|(key, _)| *key)
        })
        .map(|key| (key, branch_cost(graph, key, &cost_of)))
        .collect();
    CostReport { program: cost_of[&entry].clone(), branches }
}

/// Everything that can follow one output branch. The functions that follow a branch all run,
/// so their costs add. (A function that several of them lead to is counted once per path, which
/// can only overstate.)
fn branch_cost(graph: &CostGraph, key: (u32, usize), cost_of: &HashMap<u32, Cost>) -> Cost {
    graph.branches.get(&key).into_iter().flatten()
        .map(|successor| cost_of[successor].clone())
        .fold(Cost::Bounded(Polynomial::default()), add_costs)
}

/// The worst case over the output branches of `function`.
fn worst_branch_cost(graph: &CostGraph, function: u32, cost_of: &HashMap<u32, Cost>) -> Cost {
    graph.branches.range((function, 0)..=(function, usize::MAX))
        .map(|(key, _)| branch_cost(graph, *key, cost_of))
        .fold(Cost::Bounded(Polynomial::default()), max_costs)
}

fn add_costs(left: Cost, right: Cost) -> Cost {
    match (left, right) {
        (Cost::Bounded(left), Cost::Bounded(right)) => Cost::Bounded(left.add(&right)),
        (Cost::Unbounded { loop_functions }, _) | (_, Cost::Unbounded { loop_functions }) =>
            Cost::Unbounded { loop_functions },
    }
}

fn max_costs(left: Cost, right: Cost) -> Cost {
    match (left, right) {
        (Cost::Bounded(left), Cost::Bounded(right)) => Cost::Bounded(left.max(&right)),
        (Cost::Unbounded { loop_functions }, _) | (_, Cost::Unbounded { loop_functions }) =>
            Cost::Unbounded { loop_functions },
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
    fn the_growth_bound_needs_sizes_of_at_least_one() {
        let cost = Polynomial::one().add(&Polynomial::symbol(N));
        assert_eq!(cost.big_o(), Polynomial::symbol(N).big_o(), "the constant is dropped");
        // With every size at least 1 the dropped term is at most a constant factor.
        assert_eq!(cost.evaluate(&sizes(&[(N, 1)])), Ok(2));
        // At size 0 the bound says nothing is applied, yet one application happens.
        assert_eq!(cost.evaluate(&sizes(&[(N, 0)])), Ok(1));
    }

    #[test]
    fn coefficients_are_exact_beyond_machine_integers() {
        let huge = Polynomial(BTreeMap::from([(Monomial::symbol(N), BigUint::from(u64::MAX))]));
        let doubled = huge.add(&huge);
        assert_eq!(doubled.evaluate(&sizes(&[(N, 1)])), Ok(2 * u128::from(u64::MAX)));
        // The product has coefficient 2 * MAX^2 (129 bits): exact, so a zero size still gives 0,
        // and any other size is refused instead of wrapping.
        let product = doubled.mul(&huge);
        assert_eq!(product.evaluate(&sizes(&[(N, 0)])), Ok(0));
        assert_eq!(product.evaluate(&sizes(&[(N, 1)])), Err(EvalError::Overflow));
        let past = product.mul(&huge);
        assert_eq!(past.big_o(), poly(&[N, N, N]).big_o());
    }

    #[test]
    fn overflow_is_reported_instead_of_wrapping() {
        let cost = Polynomial::symbol(N).mul(&Polynomial::symbol(N));
        assert_eq!(cost.evaluate(&sizes(&[(N, usize::MAX)])), Ok((usize::MAX as u128) * (usize::MAX as u128)));
        let cubed = cost.mul(&Polynomial::symbol(N)).mul(&Polynomial::symbol(N));
        assert_eq!(cubed.evaluate(&sizes(&[(N, usize::MAX)])), Err(EvalError::Overflow));
    }

    fn name(symbol: Symbol) -> String {
        ["n", "m", "k"][symbol as usize].to_string()
    }

    fn poly(symbols: &[Symbol]) -> Polynomial {
        symbols.iter().fold(Polynomial::one(), |product, symbol| {
            product.mul(&Polynomial::symbol(*symbol))
        })
    }

    #[test]
    fn leading_terms_drop_dominated_and_constant_terms() {
        let cost = poly(&[N, M]).add(&poly(&[N])).add(&Polynomial::one());
        assert_eq!(cost.big_o().render(&name), "O(m*n)");
    }

    #[test]
    fn incomparable_terms_both_remain() {
        let cost = poly(&[N, N]).add(&poly(&[M]));
        assert_eq!(cost.big_o().render(&name), "O(n^2 + m)");
    }

    #[test]
    fn constants_and_nothing_render_distinctly() {
        assert_eq!(Polynomial::one().add(&Polynomial::one()).big_o().render(&name), "O(1)");
        assert_eq!(Polynomial::default().big_o().render(&name), "0");
    }

    #[test]
    fn alternatives_take_the_larger_bound_and_sequences_add() {
        assert_eq!(poly(&[N]).max(&poly(&[M])).big_o().render(&name), "O(n + m)");
        assert_eq!(poly(&[N]).add(&poly(&[N])).evaluate(&sizes(&[(N, 3)])), Ok(6));
        assert_eq!(poly(&[N]).max(&poly(&[N])).evaluate(&sizes(&[(N, 3)])), Ok(3));
    }

    fn graph(applications: &[(u32, Polynomial)], branches: &[((u32, usize), &[u32])]) -> CostGraph {
        CostGraph {
            applications: applications.iter().cloned().collect(),
            branches: branches.iter()
                .map(|(key, successors)| (*key, successors.iter().copied().collect()))
                .collect(),
        }
    }

    fn bounded(cost: &Cost) -> String {
        match cost {
            Cost::Bounded(polynomial) => polynomial.big_o().render(&name),
            Cost::Unbounded { .. } => "unbounded".to_string(),
        }
    }

    #[test]
    fn a_pipeline_adds_the_applications_of_its_steps() {
        // 1 -> 2 -> 3, where step 2 runs once per member of N and step 3 once per pair of N and M.
        let graph = graph(
            &[(1, Polynomial::one()), (2, poly(&[N])), (3, poly(&[N, M]))],
            &[((1, 0), &[2]), ((2, 0), &[3])],
        );
        let report = analyze(&graph, 1);
        assert_eq!(bounded(&report.program), "O(m*n)");
        assert_eq!(bounded(&report.branches[&(1, 0)]), "O(m*n)");
        assert_eq!(bounded(&report.branches[&(2, 0)]), "O(m*n)");
    }

    #[test]
    fn branches_are_costed_separately_and_the_program_takes_the_worst() {
        // 1 has two branches: one continues to a step over N, the other to a step over M.
        let graph = graph(
            &[(1, Polynomial::one()), (2, poly(&[N])), (3, poly(&[M]))],
            &[((1, 0), &[2]), ((1, 1), &[3])],
        );
        let report = analyze(&graph, 1);
        assert_eq!(bounded(&report.branches[&(1, 0)]), "O(n)");
        assert_eq!(bounded(&report.branches[&(1, 1)]), "O(m)");
        assert_eq!(bounded(&report.program), "O(n + m)");
    }

    #[test]
    fn a_branch_with_no_successor_costs_nothing() {
        let graph = graph(&[(1, Polynomial::one())], &[((1, 0), &[])]);
        let report = analyze(&graph, 1);
        assert_eq!(bounded(&report.branches[&(1, 0)]), "0");
        assert_eq!(bounded(&report.program), "O(1)");
    }

    #[test]
    fn a_loop_has_no_bound_and_names_its_functions() {
        // 1 -> 2 -> 3 -> 2
        let graph = graph(
            &[(1, Polynomial::one()), (2, Polynomial::one()), (3, Polynomial::one())],
            &[((1, 0), &[2]), ((2, 0), &[3]), ((3, 0), &[2])],
        );
        let report = analyze(&graph, 1);
        assert_eq!(report.program, Cost::Unbounded { loop_functions: vec![2, 3] });
        assert!(matches!(report.branches[&(1, 0)], Cost::Unbounded { .. }));
    }

    #[test]
    fn a_function_that_returns_to_itself_is_a_loop() {
        let graph = graph(&[(1, Polynomial::one())], &[((1, 0), &[1])]);
        assert_eq!(analyze(&graph, 1).program, Cost::Unbounded { loop_functions: vec![1] });
    }

    #[test]
    fn rejoining_paths_are_not_loops() {
        // 1 -> {2, 3} -> 4
        let graph = graph(
            &[(1, Polynomial::one()), (2, Polynomial::one()), (3, Polynomial::one()), (4, poly(&[N]))],
            &[((1, 0), &[2, 3]), ((2, 0), &[4]), ((3, 0), &[4])],
        );
        assert_eq!(bounded(&analyze(&graph, 1).program), "O(n)");
    }
}
