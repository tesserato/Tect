//! Differential checks of the cost report against the applications the engine enumerates.
//!
//! The claim under test: with every collection size known, no run applies more functions
//! than the cost polynomial evaluates to. Pointwise, sizes of 0 included.

use super::common::analyze_files;
use crate::cost::{self, Cost, CostGraph, Symbol};
use crate::engine::{CollectionSource, Flow};
use crate::models::hash_name;
use std::collections::{BTreeSet, HashMap};

/// One analysis: its cost graph, the sizes it was given, and what the engine enumerated.
struct Run {
    cost_graph: CostGraph,
    sizes: HashMap<Symbol, usize>,
    /// Logical applications the engine enumerated, by function.
    enumerated: HashMap<u32, usize>,
    entry: u32,
}

fn source(producer: &str, artifact: &str) -> CollectionSource {
    CollectionSource { producer_uid: hash_name(producer), branch_index: 0, artifact_uid: hash_name(artifact) }
}

fn analyse(label: &str, design: &str, given: &[(&str, usize)]) -> Run {
    let workspace = analyze_files(label, &[("root.tect", design)], "root.tect");
    let cardinalities: HashMap<CollectionSource, usize> =
        given.iter().map(|(artifact, size)| (source("main", artifact), *size)).collect();
    let mut flow = Flow::new(true).with_collection_cardinalities(cardinalities.clone());
    let graph = flow.simulate(&workspace.structure);
    let (cost_graph, _) = flow.cost_graph(&workspace.structure);
    let sizes = flow
        .metrics
        .size_variables
        .iter()
        .filter_map(|variable| cardinalities.get(&variable.source).map(|size| (variable.symbol, *size)))
        .collect();
    let mut enumerated: HashMap<u32, usize> = HashMap::new();
    for invocation in &graph.logical_invocations {
        *enumerated.entry(invocation.function_uid).or_default() += 1;
    }
    Run { cost_graph, sizes, enumerated, entry: hash_name("main") }
}

impl Run {
    fn applications(&self, function: u32) -> u128 {
        self.cost_graph.applications[&function].evaluate(&self.sizes).expect("evaluates")
    }

    /// The most applications any run can make. A run picks one output branch per function it
    /// applies, and then every function that can follow that branch runs. Functions reached
    /// along several paths are counted once per path, so this can only overstate.
    fn worst_total(&self) -> u128 {
        fn total(run: &Run, function: u32, on_path: &mut BTreeSet<u32>) -> u128 {
            assert!(on_path.insert(function), "a loop in a design that must be loop-free");
            let branches: BTreeSet<usize> = run
                .cost_graph
                .branches
                .range((function, 0)..=(function, usize::MAX))
                .map(|((_, branch), _)| *branch)
                .collect();
            let after = branches
                .iter()
                .map(|branch| {
                    run.cost_graph.branches[&(function, *branch)]
                        .iter()
                        .map(|successor| total(run, *successor, on_path))
                        .sum::<u128>()
                })
                .max()
                .unwrap_or(0);
            on_path.remove(&function);
            run.applications(function) + after
        }
        total(self, self.entry, &mut BTreeSet::new())
    }

    /// Asserts the claim and returns the program bound, evaluated.
    fn assert_sound(&self, what: &str) -> u128 {
        // 1. Where the engine enumerated the applications of a function, the polynomial counts them exactly.
        for (function, count) in &self.enumerated {
            assert_eq!(*count as u128, self.applications(*function), "{what}: applications of function {function}");
        }
        // 2. No run applies more functions than the program bound.
        let report = cost::analyze(&self.cost_graph, self.entry);
        let Cost::Bounded(program) = &report.program else { panic!("{what}: unbounded") };
        let bound = program.evaluate(&self.sizes).expect("evaluates");
        let worst = self.worst_total();
        assert!(worst <= bound, "{what}: a run applies {worst} functions, the bound is {bound}");
        bound
    }
}

const PRODUCT_ZIP: &str = "\
variable A
variable B
variable C
variable D
variable Done
variable Also
function main
    > [A], [B], [C], [D]
function Both A * B
    > Done
function Pairs C ~ D
    > Also
";

#[test]
fn products_and_zips_count_exactly_for_every_size() {
    for a in 0..=4 {
        for b in 0..=4 {
            let run = analyse(&format!("cs-pz-{a}-{b}"), PRODUCT_ZIP, &[("A", a), ("B", b), ("C", b), ("D", b)]);
            let bound = run.assert_sound(&format!("A={a} B={b}"));
            assert_eq!(bound, 1 + (a * b) as u128 + b as u128, "main, A*B of Both, B of Pairs");
        }
    }
}

#[test]
fn a_mismatched_zip_is_never_counted_as_a_bound() {
    // The engine rejects it; the estimate must not claim a count.
    let design = "variable A\nvariable B\nvariable Done\nfunction main\n    > [A], [B]\nfunction Pairs A ~ B\n    > Done\n";
    let workspace = analyze_files("cs-mismatch", &[("root.tect", design)], "root.tect");
    let sizes = HashMap::from([(source("main", "A"), 3), (source("main", "B"), 4)]);
    let mut flow = Flow::new(true).with_collection_cardinalities(sizes);
    let graph = flow.simulate(&workspace.structure);
    assert!(graph.logical_invocations.iter().all(|i| i.function_uid != hash_name("Pairs")));
}

const GROUPED: &str = "\
variable A
variable B
variable C
variable Done
function main
    > [A], [B], [C]
function Join (A ~ B) * C
    > Done
";

#[test]
fn grouped_expressions_count_exactly() {
    for (a, c) in [(0, 3), (1, 1), (3, 4), (5, 0), (2, 7)] {
        let run = analyse(&format!("cs-grouped-{a}-{c}"), GROUPED, &[("A", a), ("B", a), ("C", c)]);
        let bound = run.assert_sound(&format!("A=B={a} C={c}"));
        assert_eq!(bound, 1 + (a * c) as u128, "main plus A*C applications of Join");
    }
}

const NESTED: &str = "\
variable Page
variable Para
variable Note
variable Report
function main
    > [Page]
function Split Page
    > Para
function Annotate Para
    > Note
function Summarize [Note]
    > Report
";

#[test]
fn nested_expansion_follows_the_sizes_it_produces() {
    for pages in 0..=5 {
        let run = analyse(&format!("cs-nested-{pages}"), NESTED, &[("Page", pages)]);
        // main, Split per page, Annotate per page (one member each), Summarize once.
        let bound = run.assert_sound(&format!("pages={pages}"));
        assert_eq!(bound, 2 + 2 * pages as u128);
    }
}

const BRANCHES: &str = "\
variable A
variable B
variable Cheap
variable Dear
variable Done
function main
    > [A], [B]
function Route A
    > Cheap
    | Dear
function Light Cheap
    > Done
function Heavy Dear, B
    > Done
";

#[test]
fn alternatives_take_the_worst_path() {
    for (a, b) in [(0, 0), (2, 3), (4, 1), (1, 6)] {
        let run = analyse(&format!("cs-branch-{a}-{b}"), BRANCHES, &[("A", a), ("B", b)]);
        run.assert_sound(&format!("A={a} B={b}"));
    }
}

#[test]
fn functions_that_follow_the_same_branch_all_run() {
    // Both consume data from the one output of main, so both are applied: 3 in all.
    let design = "variable X\nvariable Y\nvariable P\nvariable Q\nfunction main\n    > X, Y\nfunction F X\n    > P\nfunction G Y\n    > Q\n";
    let run = analyse("cs-parallel", design, &[]);
    assert_eq!(run.assert_sound("parallel"), 3);

    // Two consumers that each apply once per page: twice the pages, not once.
    let design = "variable Page\nvariable Para\nvariable Note\nvariable P\nvariable Q\nfunction main\n    > [Page]\nfunction Split Page\n    > Para, Note\nfunction F Para\n    > P\nfunction G Note\n    > Q\n";
    for pages in 0..=4 {
        let run = analyse(&format!("cs-twice-{pages}"), design, &[("Page", pages)]);
        assert_eq!(run.assert_sound(&format!("pages={pages}")), 1 + 3 * pages as u128);
    }
}
