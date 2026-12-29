# Tect formalization

This directory contains a Lean 4 specification of Tect's language-level model
and execution semantics. It is deliberately independent of the Rust
implementation and uses no application-specific token vocabulary.

The research tracks are kept separate from the core Tect formalization:
- `LambdaCalculus/` contains the untyped lambda-calculus feasibility study
  and supporting proofs about graph execution and token matching.
- `TuringMachine/` contains the two-counter machine model and its abstract
  graph encoding. It does not yet contain a Turing-machine-to-two-counter
  reduction.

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
  compatible beta reduction, general substitution-identity and fresh-binder
  theorems, and basic identity, constant-function, and higher-order examples.
- `LambdaCalculus/GraphExecutionBoundary.lean`: proved properties of branch
  construction and explicit continuation semantics.
- `LambdaCalculus/GuardDispatchBoundary.lean`: checked dual-rail guard
  examples showing how branch-specific route artifacts and token availability
  enable one downstream continuation and reject the other.
- `LambdaCalculus/TokenMatchingBoundary.lean`: checked properties showing
  that empty contracts are unconditionally executable and non-empty contracts
  cannot match an empty pool.
- `LambdaCalculus/TokenMultiplicityBoundary.lean`: checked examples of
  occurrence multiplicity and matching order, including the non-reuse of a
  constant occurrence and the dependence of expansion on first-match order.
- `LambdaCalculus/TokenRepresentationBoundary.lean`: proved limits on token
  metadata: contract IDs do not affect matching; single-input eligibility
  ignores runtime ID/cardinality; arbitrary injective runtime-ID relabelling
  preserves matching; and complete graph transitions commute with uniform
  additive shifts of runtime IDs and the fresh-ID cursor.
- `LambdaCalculus/AlphaSubstitution.lean`: well-scoped de Bruijn shifting
  and depth-aware instantiation, with a proof relating named capture-avoiding
  substitution to instantiation under arbitrary outer binder environments.
- `LambdaCalculus/AlphaBeta.lean`: an environment-depth-indexed beta
  relation over alpha-normalized terms, with named-to-normalized soundness
  and normalized-to-named lifting.
- `LambdaCalculus/BetaAlphaCompatibility.lean`: root contraction
  alpha-invariance, full compatible one-step alpha-invariance, and
  finite multi-step alpha-invariance, including capture and enclosing-binder
  regression examples.
- `LambdaCalculus/FEASIBILITY.md`: scope, findings, and remaining proof
  obligations for encoding lambda calculus using the existing Tect model.

The formal lambda-calculus track now has a complete alpha-invariance result
for compatible beta reduction. It remains separate from an encoding of lambda
evaluation: no concrete representation of arbitrary closures/environments or
simulation by Tect's existing transitions has yet been proved. The feasibility
study does not claim computational universality or an unrestricted
impossibility result.

- `LambdaCalculus/ControlCapacityBoundary.lean`: proves that
  function eligibility and continuation control depend only on artifact
  demand/supply counts, under the runtime unique-ID invariant.
- `LambdaCalculus/ExecutionCountAbstraction.lean`: proves exact artifact
  supply changes for matching and output production, and pairs concrete
  function successors with equal count successors.
- `LambdaCalculus/CountControlBisimulation.lean`: proves one-step and
  finite-fuel count-control bisimulation for concrete states with equal
  control and artifact supplies.
- `LambdaCalculus/CountTransitionModel.lean`: defines the count-only
  execution and continuation functions.
- `LambdaCalculus/CountExecutionSimulation.lean`: proves finite-fuel
  correspondence between concrete execution and the count-only model.
- `LambdaCalculus/PetriTransitionBoundary.lean`: expresses function/branch
  updates as fixed input/output count vectors and proves monotonicity and the
  absence of exact zero-tests at the eligibility level.
- `LambdaCalculus/FinitePlaceBoundary.lean`: proves that a fixed program's
  concrete and count-only executions remain within the finite artifact
  universe determined by initial inputs and static outputs.
- `LambdaCalculus/FiniteControlBoundary.lean`: proves that all reachable
  ready/blocked control IDs belong to a finite program-derived universe, and
  combines the control and artifact bounds for concrete and count-only
  execution frontiers.
- `LambdaCalculus/PetriTransitionBoundary.lean`: includes a finite static
  catalogue of function/branch input-output vector transitions and proves
  monotonicity of executable transitions and the absence of exact zero-tests
  at function eligibility.

For a fixed program, the resulting abstraction has finitely many control
locations and finitely many artifact places, with unbounded natural-number
counts. Ordinary executable function/branch transitions are monotone.
Constants act as read-and-return weights; variable and error inputs are
consumed. Token order, concrete IDs, and cardinality do not affect future
control or artifact counts under the established bisimulation. An inferred
branch with no eligible destination produces a terminal `completed`
observation; this is a no-successor classification, not a transition to a
further function. The operational characterization still does not establish
a general impossibility theorem for every lambda-term representation.

## Turing-machine track

See [TuringMachine/README.md](TuringMachine/README.md) for the current
two-counter-machine scope and the outstanding reduction obligations.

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
