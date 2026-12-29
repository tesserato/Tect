# Tect formalization

This directory contains a Lean 4 specification of Tect's language-level model
and execution semantics. It is deliberately independent of the Rust
implementation and uses no application-specific token vocabulary.

What is and is not claimed is listed in [CLAIMS.md](CLAIMS.md); Tect is not
claimed to be Turing complete.

The research tracks are kept separate from the core Tect formalization. They
are boundary studies: they establish what the current semantics can and cannot
express, and their negative results are as important as the positive ones.
- `LambdaCalculus/` contains the untyped lambda-calculus feasibility study
  and supporting proofs about graph execution and token matching. Its count-net
  results characterize the analysis as a finite-control monotone system.
- `TuringMachine/` contains the two-counter machine model and its abstract
  graph encoding. It does not contain a Turing-machine-to-two-counter
  reduction.
- `ComputationalUniversality/` contains a compilation of two-counter machines
  into an extended semantics with absence guards, which the current language
  does not have.

## Build

Install Lean using [elan](https://github.com/leanprover/elan), then run:

```sh
cd formalization
lake update
lake build
```

The Lean project uses the standard library only.

## Core layout

- `Tect/Core/Types.lean`: declarations, branch contracts, a single main
  entry point, runtime state, and execution outcomes.
- `Tect/Semantics/Execution.lean`: input matching, fresh occurrence-ID
  allocation, branch production, successor inference, and bounded graph execution.
- `Tect/Properties/Execution.lean`: proved properties of matching,
  production, branching, and bounded execution.
- `Tect/Refinement/RustEngine.lean`: normalized Rust token-pool view and the
  still-limited single-input matcher bridge.
- `Tect.lean`: public import entry point for the core formalization and both
  research tracks.

## Lambda-calculus track

- `LambdaCalculus/LambdaCalculus.lean`: named untyped lambda terms,
  de Bruijn-based alpha-equivalence, capture-avoiding substitution,
  compatible beta reduction, substitution identity and fresh-binder theorems,
  and basic identity, constant-function, and higher-order examples.
- `LambdaCalculus/AlphaSubstitution.lean`: well-scoped de Bruijn shifting
  and depth-aware instantiation, with a proof relating named capture-avoiding
  substitution to instantiation under arbitrary outer binder environments.
- `LambdaCalculus/AlphaBeta.lean`: an environment-depth-indexed beta
  relation over alpha-normalized terms, with named-to-normalized soundness
  and normalized-to-named lifting.
- `LambdaCalculus/BetaAlphaCompatibility.lean`: full compatible one-step
  alpha-invariance and finite multi-step alpha-invariance, including
  capture-avoidance and enclosing-binder regression examples.
- `LambdaCalculus/GraphExecutionBoundary.lean` and
  `LambdaCalculus/GuardDispatchBoundary.lean`: branch construction,
  explicit continuation semantics, and dual-rail guard examples.
- `LambdaCalculus/TokenMatchingBoundary.lean`,
  `LambdaCalculus/TokenMultiplicityBoundary.lean`, and
  `LambdaCalculus/TokenRepresentationBoundary.lean`: matcher success,
  occurrence multiplicity/order, constant non-reuse, metadata irrelevance,
  injective ID relabelling, and cross-artifact projection results.
- `LambdaCalculus/ControlCapacityBoundary.lean`: function eligibility and
  continuation control depend only on artifact demand/supply counts, under
  the runtime unique-ID invariant.
- `LambdaCalculus/ExecutionCountAbstraction.lean`,
  `LambdaCalculus/CountControlBisimulation.lean`,
  `LambdaCalculus/CountTransitionModel.lean`, and
  `LambdaCalculus/CountExecutionSimulation.lean`: exact supply changes and
  one-step, function-level, and finite-fuel correspondence between concrete
  graph execution and the count-only model.
- `LambdaCalculus/PetriTransitionBoundary.lean`,
  `LambdaCalculus/FinitePlaceBoundary.lean`, and
  `LambdaCalculus/FiniteControlBoundary.lean`: fixed vector transitions,
  monotonicity, and finite artifact-place/control universes.
- `LambdaCalculus/CountNetPhaseModel.lean` and
  `LambdaCalculus/CountNetMonotonicity.lean`: finite phase-net catalogue,
  enabled arcs, read-only inferred dispatch, explicit jumps, path monotonicity,
  and finite-place/control support.
- `LambdaCalculus/CountNetMacroSimulation.lean`: every ready-to-ready
  count-graph successor is represented by a two-arc invocation/dispatch path.
- `LambdaCalculus/CountNetMacroCompleteness.lean`: converse reflection and
  an iff theorem for well-formed programs; a two-arc phase-net path between
  invocation phases corresponds exactly to a ready-to-ready count-graph
  successor.
- `LambdaCalculus/CountNetPathSimulation.lean` and
  `LambdaCalculus/CountNetPathCompleteness.lean`: exact finite-path
  correspondence between ready-to-ready count-graph paths and phase-net paths
  between invocation phases, for well-formed programs.
- `LambdaCalculus/ConcreteCountNetSimulation.lean`: bounded concrete
  execution frontiers refine their count-only counterparts from an initial
  state satisfying the runtime occurrence-identity invariant.
- `LambdaCalculus/CountNetDeadlockBoundary.lean`: completed, unresolved, and
  ineligible states are terminal no-successor outcomes; ineligible resolved
  functions use the unique-ID condition from `Program.WellFormed`.
- `LambdaCalculus/ChurchZeroTestBoundary.lean`: Church zero/one zero-test
  reductions and an impossibility theorem for count-vector encodings with
  ordered zero/one markings and distinct fixed Boolean result phases.
- `LambdaCalculus/ClosureEncodingBoundary.lean`: site-only closures lose
  captured environments; different cross-artifact pairings can collapse to
  the same count-only configuration.
- `LambdaCalculus/FEASIBILITY.md`: scope, findings, and remaining proof
  obligations for encoding lambda calculus using the existing Tect model.

The formal lambda-calculus track proves full alpha-invariance of compatible
beta reduction. The Tect execution analysis is characterized by a finite-place,
finite-control vector-transition system with unbounded counts. For well-formed
programs, finite ready-to-ready count-graph paths correspond exactly to
finite phase-net paths between invocation phases. Concrete bounded execution
frontiers refine their count-only projections under the runtime identity
invariant. Executable transitions are monotone; terminal `blocked` and
`completed` outcomes are deadlock classifications, not computation phases
that continue after a negative test. The ordered count-vector Church zero-test encoding class with distinct fixed
Boolean result phases, site-only closures, and cross-artifact-adjacency
layouts are ruled out. General lambda-term representation remains unresolved.

## Turing-machine track

See [TuringMachine/README.md](TuringMachine/README.md) for the current
two-counter-machine scope and the outstanding reduction obligations.

## Computational-universality track

This track studies a hypothetical extension, not the language. See
[ComputationalUniversality/README.md](ComputationalUniversality/README.md)
for the guarded-transition extension. It defines finite
artifact-multiplicity markings, presence/absence guards, atomic
consume/produce effects, and a finite two-counter-machine compiler. The Lean
proof establishes exact one-step and finite-fuel correspondence between a
finite two-counter machine and its compiled guarded architecture.

This is a proof of the formal extension, not yet of the current Tect parser or
Rust runtime. Concrete syntax, runtime implementation, and a Rust-to-Lean
refinement remain outstanding. The standard theorem that finite two-counter
Minsky machines are Turing complete is cited in the track README; it is not
re-proved in Lean.

## Graph execution rules

A program has one entry-point function, represented by the function whose
source name is `main`. Its input contract seeds the initial external tokens.
There is no source-ordered invocation list.

Each output branch may carry a `next` target. That target constrains the
control continuation for that branch. When it is absent, a successor is
inferred if that branch produces an artifact consumed by the candidate and
the candidate's complete input contract is available in the current pool.
Every eligible candidate is explored; source declaration order does not select
one. Explicit control continuation and inferred data dependencies remain
separate concepts.

A zero-output function is terminal. Terminal and blocked paths are retained
distinctly. A bounded run reports `incomplete` while any path still has a ready
function; fuel exhaustion is never reported as successful termination.
Cycles are allowed by the transition relation.

Tect's `[Symbol]` collection marker is retained as cardinality/expansion
metadata, not a general-purpose list type. The current Rust simulator marks
a consumer as expanded and carries that metadata to its outputs; it does not
execute a separate consumer invocation for every member of an abstract
collection. That operational expansion remains a separate implementation
obligation.


## Additional lambda-calculus properties

The lambda-calculus study now includes checked substitution identity and
no-op laws, fresh-name correctness, de Bruijn-based alpha-equivalence, fresh
binder renaming, and free-variable preservation under alpha-equivalence.
The matcher boundary also includes a token-extension monotonicity theorem:
adding tokens cannot disable an already eligible function.


- `LambdaCalculus/TokenCardinalityBoundary.lean`: proves that runtime
  cardinality changes do not affect match success or inferred continuation
  selection, although they can affect collection-expansion metadata.

- `LambdaCalculus/PositiveGuardBoundary.lean`: proves that positive
  input-contract eligibility cannot implement an exact artifact-absence
  guard. The result is deliberately scoped to direct eligibility guards.

The positive-guard theorem is a specific obstruction, not a proof that every
possible indirect encoding is impossible. A universality result still
requires a concrete representation and a beta-step simulation theorem.

- `LambdaCalculus/ClosureEncodingBoundary.lean`: tests a concrete flat
  closure-layout attempt in which variable slots and closure-site markers are
  paired by token adjacency. It proves that distinct such pairings can have
  identical per-artifact projections and therefore identical finite-depth
  execution observations. This rules out adjacency as a usable binding
  relation, not every possible closure representation.

- `LambdaCalculus/SubstitutionLaws.lean`: proves the standard free-variable
  containment law for capture-avoiding substitution: every free variable in
  the result either remains free in the original term (and is not the
  substituted name) or occurs free in the replacement.

- `LambdaCalculus/BetaProperties.lean`: proves that compatible beta
  reduction cannot increase the set of free variables. The root contraction
  case follows from the exact free-variable equation for substitution.

- `LambdaCalculus/BetaAlphaCompatibility.lean`: proves full one-step
  alpha-invariance of compatible beta reduction and its finite multi-step
  extension. The proof covers root contractions, both application positions,
  and reductions beneath abstractions, including asymmetric capture-avoidance
  and enclosing-binder regression cases.

- `matchInputs_append_preserves_result` in
  `LambdaCalculus/TokenMonotonicityBoundary.lean` proves that appending a
  suffix preserves the complete successful match result, including the
  residual prefix state, expansion flag and constant-use IDs; the suffix is
  retained untouched.

The closure-layout attempt now covers two additional cases: a site-only token
cannot distinguish closures with different captured environments, and
single-input eligibility cannot recover omitted environment data from runtime
occurrence IDs or cardinality.

The closure-layout development exposes
`runFuel_preserves_configuration_projection`, a generic theorem stating
that per-artifact projection equivalence is preserved by every finite-depth
execution frontier, for every program.

- `substitute_free_variables_iff` in
  `LambdaCalculus/SubstitutionLaws.lean` proves the exact free-variable
  equation for capture-avoiding substitution: variables from the replacement
  are introduced precisely when the substituted variable occurs free in the
  original term.

- `LambdaCalculus/SubstitutionComposition.lean`: proves same-variable and
  distinct-variable substitution-composition equations as structural
  equalities under explicit conservative binder-freshness conditions.
- `LambdaCalculus/SubstitutionCompositionAlpha.lean`: proves both composition
  laws modulo alpha-equivalence, removing binder-freshness restrictions and
  retaining only the standard distinct-variable non-capture condition.

- `LambdaCalculus/AlphaEquivalenceContext.lean`: proves that
  alpha-equivalence is preserved under arbitrary outer binder environments,
  and establishes congruence under application and abstraction contexts.

- `substitute_distinct_variable_composition` in
  `LambdaCalculus/SubstitutionComposition.lean` proves the standard
  composition equation for distinct substitution variables under an explicit
  non-capture freshness condition.

- `LambdaCalculus/SubstitutionAlphaCompatibility.lean`: proves that
  capture-avoiding substitution respects alpha-equivalent replacements when
  both replacements are fresh for every binder in the source term.

- `LambdaCalculus/SubstitutionAlphaSourceBoundary.lean`: proves that
  capture-avoiding substitution preserves a fresh renaming of an enclosing
  binder, under explicit freshness assumptions for the target and replacement. It also proves that substitution for the binder itself commutes with a fresh binder renaming when the replacement is binder-safe, yielding alpha-equivalent root beta-contracta in that capture-free case.
- `LambdaCalculus/SubstitutionAlphaSourceCompatibility.lean`: proves source-side, replacement-side, and joint source/replacement alpha-equivalence compatibility for arbitrary terms, without binder-safety side conditions. It relates named capture-avoiding substitution to substitution over de Bruijn-normalized terms.

- `LambdaCalculus/TokenCountBoundary.lean`: proves a multi-input
  count-capacity characterization. Under globally unique runtime occurrence
  IDs, match success is determined exactly by per-artifact demand versus
  supply counts plus artifact declaration. It also proves the local
  supply-decrement law, cardinality-metadata independence, and invariance of
  success under changes to concrete IDs and token ordering that preserve
  artifact counts. Within-artifact order can still affect expansion metadata.
