# Lambda-calculus feasibility study

## Scope

This study evaluates whether the existing Tect language and execution model can
faithfully represent untyped lambda calculus. It does not change Tect syntax,
the Rust engine, or the formal Tect semantics.

The starting point is the graph-execution model at
`architecture/graph-execution-universality`. All conclusions below are about
that model, not about a hypothetical extension.

## Formal lambda calculus

`LambdaCalculus/LambdaCalculus.lean` defines named untyped lambda terms,
free-variable and name collection, capture-avoiding substitution, and
compatible beta reduction (including reduction beneath abstractions and in
either side of an application). The examples cover identity, constant
functions, higher-order application, capture avoidance, and shadowing. A
general theorem also establishes the substitution identity law: substituting
a variable for itself leaves every term unchanged. The fresh-name construction is also proved to choose a name absent from the
body, replacement, substituted name, and original binder.

Alpha-equivalence is defined by a de Bruijn representation that preserves
free-variable names while replacing bound variables with their lexical
indices. The relation is proved reflexive, symmetric, and transitive. A
general theorem proves that renaming a binder to a name absent from its body
preserves alpha-equivalence, including beneath nested abstractions.

The substitution development now relates named capture-avoiding substitution
to depth-aware de Bruijn instantiation. The correspondence is valid beneath
arbitrary outer binder environments, including when the argument refers to
those enclosing binders. `AlphaSubstitution.lean` defines the
well-scopedness, shifting, and instantiation operations used by that proof.

`AlphaBeta.lean` defines beta reduction over alpha-normalized terms,
indexed by the surrounding binder depth. It proves both directions needed
for the correspondence: named beta steps induce normalized steps, and every
normalized step can be lifted to a named step from any representation with
the same normal form.

`BetaAlphaCompatibility.lean` proves
`beta_respects_alpha_equivalence` for the full compatible beta
relation: reductions at the root, in either application position, and beneath
abstractions all have matching reductions from alpha-equivalent terms. The
finite reflexive-transitive closure is also alpha-invariant modulo
alpha-equivalence. Regression examples cover asymmetric capture avoidance and
an argument that refers to an enclosing binder beneath a nested abstraction.

These results close the alpha-invariance obligation. They do not establish
confluence, normalization, or computational universality.

## Relevant Tect semantics

The formal core represents a program as finite lists of artifact declarations,
groups, and static function definitions, plus one entry point. A function has
a static identity, an input-token contract, and alternative output branches.
A token contains an occurrence ID, artifact ID, and unitary/collection
cardinality. Runtime state contains an available-token pool, expansion
metadata, consumed constant IDs, and a fresh-token counter.

There is no first-class closure or function-valued runtime object in these
definitions. A function definition is a static graph node, not a value that
can be produced, stored in a token, passed as an argument, or returned by
another function. The execution semantics has no substitution operation over
runtime values.

## Branching and conditional dispatch

The formal results establish:

- `branchSuccessors_preserves_branch_order`: every supplied output branch is
  retained in the same order.
- `branchSuccessors_count`: exactly one successor is created per supplied
  output branch.
- `branchSuccessors_shape_independent_of_state`: branch identities and order
  do not depend on the runtime token pool.
- `explicit_continuation_is_direct`: `next` directly supplies a continuation
  target.
- The dual-rail guard examples show that a branch-specific route artifact
  combined with one of two guard tokens can enable one downstream continuation
  and reject the other.

Tect does not predicate-select which output branches a function creates.
However, inferred continuation eligibility is state-dependent: a destination
must match its complete input contract. A restricted conditional dispatch can
therefore be expressed by combining route artifacts with guard tokens.

This is not yet a complete conditional evaluator. The formal examples do not
prove that inactive branch paths cannot leave observable completed paths, nor
do they define which completed paths count as successful results. Any
candidate encoding must define its observation relation and prove that
unintended paths cannot produce spurious results.

## Token matching and multiplicity

The input matcher is a positive contract matcher. For each required token it
searches the available pool from left to right for the first occurrence with
the required artifact ID whose occurrence ID has not already been used for
another requirement. It then checks the artifact declaration and continues.
Constants remain in the pool but an occurrence cannot satisfy two requirements
in the same match; variables and errors are consumed.

The `TokenMatchingBoundary.lean` results establish:

- An empty input contract always matches, independently of the pool.
- A function with an empty input contract is always eligible for inferred
  continuation, independently of the pool.
- A non-empty contract cannot match an empty pool.

There is no direct negative input requirement meaning “artifact X must be
absent”. A required artifact's absence makes the match fail; absence is not
itself a successful guard condition.

The `TokenMultiplicityBoundary.lean` results establish:

- One variable occurrence cannot satisfy two repeated requirements because
  the first match consumes it.
- Two distinct variable occurrences can satisfy two repeated requirements.
- One constant occurrence cannot satisfy two repeated requirements either:
  constants remain in the pool, but their occurrence IDs are marked used
  during a single match.

Thus multiplicity is a resource constraint, not merely a count annotation.
Any representation of variable bindings or environments using repeated
requirements must account for occurrence identity, consumption, and the
special constant reuse rule.

## Token representation and observational limits

The `TokenRepresentationBoundary.lean` theorems establish that changing
contract occurrence IDs cannot change matching for any input contract, and
that matching is equivariant under any injective relabelling of runtime IDs
when the pool and used-ID set are relabelled consistently. The
matcher reads each requirement's artifact and cardinality, but never its
declared occurrence ID.

For a single input requirement, matching succeeds exactly when the pool
contains at least one token with the required artifact and that artifact has
a declaration. The matcher does not inspect the candidate runtime token's
occurrence ID or cardinality when deciding this single-input eligibility
question.

For an arbitrary multi-input contract, reassigning the cardinality of any required token also preserves success or failure: contract cardinality changes the expansion flag, not candidate selection or eligibility. Artifact-demand counts likewise ignore contract occurrence IDs and cardinality. Under globally unique runtime occurrence IDs, filtering a selected ID decreases exactly one artifact's supply count; this remains true for constants, whose physical tokens stay in the pool but are excluded from later matching through the used-ID set. This does not mean occurrence IDs and cardinalities are globally irrelevant.
For multiple requirements, used occurrence IDs enforce distinct matches.
For a unitary requirement matched against a collection token, cardinality
triggers expansion. The matcher also selects the first eligible occurrence
of the required artifact. Reversing two occurrences of that artifact can
therefore change the expansion flag when their cardinalities differ.

The `SameArtifactProjection` relation compares pools by their ordered
subsequence for each artifact, deliberately ignoring interleaving between
different artifact types. The theorem
`matchInputs_artifact_interleaving_invariant` proves that this is a
sufficient equivalence for the complete matcher: equivalent pools agree on
success/failure, the expansion flag, and consumed-constant occurrence IDs;
their residual pools retain the same per-artifact projections.

Consequently, cross-artifact interleaving is not observable by input matching.
Order within an artifact's own subsequence is observable, because the matcher
selects its first unused occurrence. This is a more precise description than
saying simply that token-list order matters.

Several further theorems make the observable information precise:

- `matchInputs_runtime_id_renaming_equivariant`: any injective renaming of
  runtime occurrence IDs, applied consistently to the available pool and
  per-match used-ID set, preserves matching modulo the same renaming of the
  residual pool and constant-use result. Absolute numeric labels are not
  observed by the matcher; equality/distinctness relationships are.
- `collapsing_distinct_occurrence_ids_blocks_repeated_inputs`: injectivity
  matters. Merging two distinct occurrence IDs can make a repeated-input
  match fail because one identity cannot fulfil two requirements.
- `matchInputs_ignores_unrelated_prepended_artifact`: prepending an occurrence
  whose artifact is absent from the entire contract leaves matching
  unchanged and preserves that occurrence at the front of the residual pool.
- `matching_order_can_change_collection_expansion`: the first eligible
  occurrence is observable through the expansion flag when same-artifact
  occurrences have different cardinalities.
- `stepConfiguration_additive_id_shift_equivariant`: a complete graph
  transition is preserved when every runtime occurrence ID, the state's
  consumed-constant IDs, and its fresh-ID cursor are shifted by the same
  fixed offset.

These results have different scopes. Arbitrary injective renaming is proved
for matching only. Full transition equivariance is proved for uniform
additive shifts, because fresh output allocation uses numeric successor
arithmetic. An arbitrary injective renaming need not preserve that operation.

The result is not an impossibility theorem for graph encodings. Static graph
topology can encode finite structure, and repeated token occurrences can
encode bounded multiplicity. The unresolved question is whether these
mechanisms can represent arbitrary, dynamically changing nested syntax and
environments while preserving lambda application.

## Indirect encodings: open obligations

A more elaborate encoding could combine branch alternatives, route artifacts,
guard tokens, token multiplicities, and graph topology. No complete encoding
of arbitrary lambda terms has been supplied.

Such an encoding must define:

1. A representation relation between arbitrary lambda terms and Tect programs
   plus runtime states.
2. How variables, nested abstractions, environments, and function-valued
   arguments are represented without runtime closure values.
3. How application and capture-avoiding substitution are implemented solely
   through existing Tect transitions.
4. How guard-token and multiplicity invariants are initialized and preserved.
5. How inactive branch paths are treated and why they cannot produce
   spurious observable results.
6. A beta-step simulation theorem, plus a converse/no-spurious-results
   theorem for all Tect execution paths.

The absence of first-class closures is an obstacle to direct compositional
representation, not by itself a universal impossibility theorem. An indirect
encoding might represent a closure as a graph plus environment tokens, but
the semantics must still demonstrate how application selects and executes
the correct body and environment.

## Feasibility result

A faithful encoding of higher-order lambda terms has not been established.
The current results identify five concrete properties:

1. Output branch construction is independent of runtime state.
2. Continuation eligibility is state-dependent and can implement restricted
   conditional dispatch with positive guard tokens.
3. Input contracts do not directly express negative requirements.
4. Token occurrence multiplicity and identity constrain how repeated
   requirements can be satisfied.
5. Contract occurrence IDs are ignored by matching; runtime token metadata
   cannot affect eligibility for a single input requirement.
6. Matching is equivariant under arbitrary injective runtime-ID relabelling.
   A complete graph transition is equivariant under uniform additive shifts
   when the available pool, consumed-constant IDs, and fresh-ID cursor are
   shifted together.
7. Cross-artifact interleaving does not affect the complete matcher when
   per-artifact ordered subsequences are preserved; within-artifact order can
   affect first-match selection and expansion.

No unrestricted impossibility theorem is claimed. The current results
establish neither computational universality of Tect nor the impossibility of
every indirect encoding.

## Finite-place count execution model

The count abstraction is connected to the complete bounded graph semantics,
then expanded into a phase-based vector-transition system.

- `ControlCapacityBoundary.lean` proves that, under unique runtime
  occurrence IDs, inferred function eligibility is determined exactly by
  per-artifact demand versus supply. Equal artifact supplies therefore give
  equal continuation control locations.
- `ExecutionCountAbstraction.lean` proves the exact residual-pool equation:
  successful matching removes one occurrence for every matched variable/error
  input and removes none for constants. Producing a fixed branch adds exactly
  that branch's artifact counts; fresh IDs and expansion metadata do not
  change those counts.
- `CountControlBisimulation.lean` lifts this to a one-step and finite-fuel
  correspondence between concrete configurations with equal control and
  artifact supplies. Both pools must satisfy the runtime identity invariant.
- `CountTransitionModel.lean` defines the count-only function and
  continuation semantics. A successful concrete function execution has a
  count-model execution with the same branch order and exactly matching
  successor supplies.
- `CountExecutionSimulation.lean` proves that every finite-fuel concrete
  frontier is paired with the corresponding count-only frontier.
- `PetriTransitionBoundary.lean` expresses each function/branch count update
  as a fixed input/output vector transition. Constant requirements are
  read-and-return weights; variable and error requirements are consumable
  weights. Eligibility and fixed-transition firing are monotone under
  component-wise increases in artifact supply.
- `FinitePlaceBoundary.lean` defines the fixed artifact-place universe from
  initial input artifacts, every artifact referenced by a function input
  contract, and every artifact in a static output branch. Every finite-fuel
  concrete and count-only execution remains supported by this universe.
- `FiniteControlBoundary.lean` proves that concrete execution remains within
  the finite control universe consisting of the entry point, declared
  function IDs, and explicit static continuation targets.
- `CountNetPhaseModel.lean` expands execution into two phases. Invocation
  arcs consume the function's input vector and return constant reads plus
  the selected branch's outputs. Inferred dispatch arcs are read-only
  self-loops over a candidate's input vector. Explicit `next` targets are
  unconditional zero-effect control arcs. The finite static arc catalogue
  contains every such transition, and every arc's input/output vectors are
  supported by the same finite place universe.
- `CountNetMonotonicity.lean` proves that arc enabling and firing are
  monotone, that any finite executable path can be replayed from a larger
  marking, and that fixed-target-phase reachability is upward closed. It also
  proves finite-place and finite-control support for every phase-net path
  from the program's initial marking.
- `CountNetMacroSimulation.lean` proves that every ready-to-ready
  successor selected by the count-only graph executor is represented by
  exactly two phase-net arcs: one invocation and one dispatch. Both explicit
  next-target and inferred-destination branches are covered.
- `CountNetMacroCompleteness.lean` proves the converse for each
  two-arc macrostep. Under the unique function-ID condition, the graph
  successor exists exactly when the corresponding invocation/dispatch
  two-step phase-net path exists.
- `CountNetPathSimulation.lean` lifts graph ready-to-ready paths to finite
  phase-net paths.
- `CountNetPathCompleteness.lean` proves the converse by pairing successive
  invocation/dispatch arcs. Its
  `countGraphReadyPath_iff_countNetPath` theorem gives exact finite-path
  correspondence between the two models for well-formed programs.
- `ConcreteCountNetSimulation.lean` packages the concrete bounded-execution
  bridge: from an initial state satisfying the runtime occurrence-identity
  invariant, every finite-fuel concrete frontier is paired with its
  count-only frontier. Control classifications are preserved and token pools
  are represented by exact artifact counts.
- `CountNetMacroCompleteness.lean` proves the converse: every two-arc
  invocation/dispatch path between invocation phases reflects a ready-to-ready
  count-graph successor. The iff theorem combines both directions for
  well-formed programs.
- `CountNetDeadlockBoundary.lean` proves that completed branches
  are dispatch deadlocks, unresolved lookups are invocation deadlocks, and
  ineligible resolved functions are invocation deadlocks under the unique
  function-ID condition supplied by `Program.WellFormed`.
- `ChurchZeroTestBoundary.lean` proves that the lambda-calculus Church
  zero-test reduces Church zero to true and Church one to false. It rules out
  any count-vector encoding whose zero marking is component-wise below its
  one marking and which uses distinct fixed phases for the true and false
  outcomes, each observed by finite reachability. The named class
  `OrderedCountChurchZeroTestFaithful` makes these assumptions explicit.
  Unary and affine multi-place encodings are corollaries.
- `ClosureEncodingBoundary.lean` gives two closure-environment serializations
  with different slot-to-capture pairings but identical per-artifact
  projections and identical count-only configurations. It also proves that
  a site-only closure token collapses closures with different captured
  environments.

For a fixed program, the executable phase-expanded model therefore has
finitely many control phases and finitely many artifact places, with
unbounded natural-number counts. The executable transition relation is
monotone: adding artifact occurrences cannot disable an arc or invalidate an
already executable finite trace. Consequently, no arc-enabling predicate or
fixed-target-phase finite reachability predicate in this model can be an
exact zero-test.

There is an important terminal-state boundary. In the graph executor, an
unresolvable or ineligible invocation is classified as `blocked`. A branch
with no explicit target and no eligible inferred destination is classified
as `completed`. Both are stable terminal classifications. In the
phase-expanded net, these are deadlocks rather than executable arcs: the
`CountNetPhase` type contains only invocation and dispatch phases, and no
transition continues computation from either terminal classification.
`CountNetDeadlockBoundary.lean` proves that the completed fallback has no
enabled dispatch arc, an unresolved function ID has no invocation arc, and
an ineligible function with a unique ID has no enabled invocation arc. The
unique-ID condition follows from `Program.WellFormed`. This does not make
completion itself monotone; adding tokens can remove the completed outcome by
enabling a dispatch destination.

The count bisimulation intentionally forgets token order, concrete occurrence
IDs, cardinality, and expansion metadata. Under the runtime identity
invariant, those fields cannot affect control or subsequent artifact counts.
This is a strong operational characterization, but not a general
impossibility theorem for lambda-calculus encodings. We have not proved that
every possible representation of arbitrary lambda terms must factor through
this count abstraction, nor have we formalized a Petri-net decidability
argument. A final impossibility result would need an explicit encoding class
and a proof that a faithful lambda evaluator cannot be simulated within it.

## Remaining proof obligations

The operational-model work is now complete at the finite-path level:

- Concrete bounded frontiers refine the count-only graph frontiers when
  the initial runtime occurrence IDs are unique and the fresh-ID cursor is
  above them. `TokenFreshnessBoundary.initialConfiguration_preserves_runtime_identity_invariant`
  establishes this from uniqueness of the entry contract's occurrence IDs,
  and `initial_runFuel_preserves_runtime_identity_invariant` preserves it
  for every finite fuel budget.
- This seed-uniqueness condition is separate from `Program.WellFormed`:
  that predicate checks function identity and reference resolution, but does
  not require `entry.consumes.map Token.id` to be duplicate-free. The
  concrete-to-count bridge therefore applies to well-formed programs with
  this additional seed condition; it is not yet a theorem about every
  program satisfying `Program.WellFormed` alone.
- For well-formed programs, finite ready-to-ready graph paths correspond
  exactly to finite phase-net paths between the corresponding invocation
  phases.
- The phase net has finite static places and control phases, unbounded
  artifact counts, and monotone executable transitions.
- Completed and blocked outcomes are represented as terminal classifications
  rather than transitions that perform a negative test.

The remaining research problem is the connection to arbitrary untyped lambda
terms, not the count-net characterization itself.

1. Specify a representation of arbitrary lambda terms, including nested
   binders, closures, and captured environments, over the existing Tect
   program and runtime state.
2. Prove invariants for variable binding, environment lookup, application,
   and closure creation/consumption. In particular, identify an association
   mechanism for captured values that is observable by existing transitions.
3. Define observable lambda results and account for all branches, including
   why blocked/completed paths cannot produce spurious results.
4. Prove forward simulation: every lambda beta step is implemented by
   existing Tect transitions.
5. Prove reverse simulation: every observable Tect result corresponds to a
   valid lambda computation.
6. If no construction is found, prove a stronger impossibility theorem for a
   precisely specified class of encodings. The ordered count-vector,
   site-only closure, and cross-artifact-adjacency results currently cover
   distinct restricted classes only.

The ordered count-vector theorem requires component-wise ordering between
the zero and one markings and distinct fixed phases for true and false,
observed by finite reachability. Encodings whose zero and one vectors are
incomparable, or whose results use a different observation model, are not
covered by that theorem.

## Current result and next boundary

The results rule out using the *absolute numeric value* of a runtime
occurrence ID as a discriminator inside input matching, but show that
equality/distinctness of occurrence IDs matters. They also show that the
absolute origin of runtime IDs does not affect a complete graph transition
when the fresh-ID cursor is shifted with them. Cross-artifact interleaving is
unobservable to the matcher when the per-artifact ordered subsequences are
preserved. Order within one artifact's subsequence can affect which occurrence
is selected and which cardinality is observed. Any encoding analysis must
therefore account for artifact identity, per-artifact order, cardinality,
occurrence-ID equality relationships, and static graph topology.

The operational count model is now characterized through complete finite
paths. Under the runtime identity invariant, concrete bounded frontiers are
paired with their count-only projections. For well-formed programs, finite
ready-to-ready graph paths and finite phase-net paths between invocation
phases correspond in both directions. The phase net has finite static places
and control phases, unbounded artifact counts, and monotone executable
transitions. Its completed and blocked classifications are terminal outcomes,
not transitions that implement a negative test.

The Church zero-test result excludes the explicitly defined
OrderedCountChurchZeroTestFaithful class: zero and one are arbitrary
count-vector markings, zero is component-wise below one, the initial phase
and distinct true/false result phases are fixed, and each result is observed
by finite reachability. This covers unary and affine additive encodings, but
not incomparable zero/one markings or different observation models.
Site-only closure tokens and cross-artifact adjacency layouts are also
excluded. These are restricted impossibility results, not a general
impossibility theorem.

The remaining question is representational: whether the existing artifact
identities, within-artifact occurrence order, multiplicity, and static graph
structure can encode dynamically nested lambda terms and captured
environments while supporting correct application and substitution. The
current closure counterexamples exclude particular association strategies,
not all possible ones.

Any negative conclusion must characterize its encoding class precisely.
The renaming theorem, monotonicity results, and closure counterexamples alone
do not establish unrestricted impossibility.

## Acceptance boundary

A successful universality result requires a concrete encoding and checked
Lean theorems showing beta-reduction simulation by existing Tect execution.
A negative result must be an impossibility theorem with assumptions that
precisely characterize its encoding class. Examples and informal analogies
alone are insufficient. No Tect language or execution changes are part of
this work.

## Proof files

- [LambdaCalculus.lean](LambdaCalculus.lean) defines the object language and beta reduction.
- [GraphExecutionBoundary.lean](GraphExecutionBoundary.lean) records branch and continuation properties of Tect.
- [GuardDispatchBoundary.lean](GuardDispatchBoundary.lean) proves the dual-rail guard examples.
- [TokenMatchingBoundary.lean](TokenMatchingBoundary.lean), [TokenMultiplicityBoundary.lean](TokenMultiplicityBoundary.lean), and [TokenRepresentationBoundary.lean](TokenRepresentationBoundary.lean) capture positive matching, occurrence identity, token order, and representation boundaries.


## Additional checked properties

The substitution development now proves:

- The substitution identity law for every term.
- A fresh-name theorem showing that a generated binder name is absent from
  the body, replacement, substituted name, and original binder.
- The exact no-op law: substitution leaves a term structurally unchanged when
  the target variable is not free in that term.
- Alpha-equivalence by de Bruijn normalization, including equivalence
  properties, fresh-binder renaming, and preservation of ordered free-variable
  lists.

The matcher development additionally proves that successful positive input
matching remains successful when any suffix of tokens is appended. Therefore
inferred function eligibility is monotone under token-pool extension. Ordinary
positive matching cannot implement a zero-test that becomes disabled when a
token of the tested artifact is added.

The interleaving result has now been lifted to a one-step
execution equivalence:

- `canExecute_artifact_interleaving_invariant`: inferred function eligibility
  is unchanged when tokens are interleaved differently across artifact types,
  provided each artifact's ordered subsequence is preserved.
- `continueFromBranch_controls_artifact_interleaving_invariant`: the
  control targets selected for one output branch are likewise unchanged.
- `SameExecutionProjection` relates states with the same fresh-ID cursor and
  identical ordered token subsequences for each artifact. It deliberately
  forgets global cross-artifact interleaving and `usedConstants`.
- `executeFunction_preserves_execution_projection` proves that corresponding
  output-branch states retain this relation.
- `continueFromBranch_preserves_configuration_projection` lifts it through
  continuation selection.
- `stepConfiguration_preserves_configuration_projection` composes those
  results into a one-step bisimulation: every successor configuration on one
  side has a corresponding successor on the other, with equal control state
  and related execution state.

The accumulated `usedConstants` field is excluded because each new input
match starts with an empty per-match used-ID set; the accumulated field is
written but not read by the execution matcher. This is a property of the
current abstract semantics, not an assumption about a possible future engine.

This rules out using *only cross-artifact interleaving* or the accumulated
constant-use field as computational storage for control flow. It does not
remove information in the ordered subsequence for an individual artifact:
token identity, cardinality, and within-artifact order remain represented.
Nor does it prove that every possible lambda-term representation loses
information in this quotient.

These results do not prove a complete lambda evaluator or an unrestricted
impossibility result for indirect encodings.


## Cardinality and control-flow boundary

The `TokenCardinalityBoundary.lean` results establish that flipping every
runtime token between unitary and collection preserves matcher success,
function eligibility, and the control states selected by inferred
continuation. Cardinality may still change the matcher's expansion flag and
therefore the cardinality metadata carried by produced outputs. It does not
select or reject a continuation directly.

This separates two channels: artifact availability and occurrence identity
determine whether a continuation is eligible; cardinality affects expansion
metadata after a match. The existing first-match theorem also shows that
cardinality can be observable through the selected occurrence's expansion
flag when same-artifact tokens are ordered differently.

## Cardinality is not a control discriminator

The `TokenCardinalityBoundary.lean` development now proves a stronger result
than the global unitary/collection flip:

- `matchInputs_success_ignores_cardinality_assignment` proves that success
  or failure is unchanged when cardinality is reassigned as an arbitrary
  function of runtime occurrence ID. No uniqueness assumption on available
  token IDs is required.
- `canExecute_ignores_cardinality_assignment` lifts this result to inferred
  function eligibility.
- `continueFromBranch_controls_ignore_cardinality_assignment` proves that
  explicit and inferred control targets selected for a supplied branch are
  unchanged under the same reassignment.

The matcher can still return a different expansion flag: it compares the
required cardinality with the selected runtime occurrence's cardinality.
That flag changes the cardinality metadata attached to produced outputs.
The later results close the multi-step control-flow gap:

- `MatchOutcomeIdentityEquivalent` compares matching results while ignoring
  expansion metadata and cardinality, but preserving success/failure, the
  ordered residual `(occurrence ID, artifact ID)` sequence, and matched
  constant occurrence IDs. `matchInputs_cardinality_assignment_preserves_identity_outcome`
  proves this relation for arbitrary cardinality assignments by occurrence ID.
- `SameExecutionIdentityState` additionally preserves accumulated
  constant-use IDs and the fresh-ID cursor. `executeFunction_preserves_identity_state`
  proves function execution preserves this relation across corresponding
  output branches, even when the expansion flags differ.
- `stepConfiguration_preserves_identity_state` lifts the relation through a
  complete graph transition, including inferred continuation selection.
- `runFuel_preserves_identity_frontier` iterates the result over any fixed
  number of transitions and the entire branching frontier.

Consequently, in the current abstract graph-execution semantics, cardinality
and expansion metadata cannot encode information that changes finite-depth
control evolution or the ordered occurrence/artifact identity state. They can
change the expansion flag and cardinality attributes attached to outputs.
This conclusion is specific to `stepConfiguration` and `runFuel`; it is not a
refinement theorem for the Rust engine, and it does not integrate the separate
logical-invocation expansion model in `Tect.Semantics.Expansion`. Nor does it
rule out representations that use artifact identities, occurrence identities,
within-artifact ordering, or static graph structure as computational state.

## Positive matching cannot implement a zero-test

The `TokenMonotonicityBoundary.lean` results make the absence limitation
explicit:

- `canExecute_monotone_under_appending` proves that a function already
  eligible in a state remains eligible after any suffix of tokens is added.
- `canExecute_cannot_be_disabled_by_adding_artifact` specializes this to
  adding one occurrence of any artifact.
- `canExecute_cannot_implement_artifact_absence_guard` records the resulting
  boundary for a tested artifact: a successful positive contract cannot
  become ineligible merely because an occurrence of that artifact appears.

This matters for the separate two-counter-machine study. Its abstract
`BranchCondition.zero` is evaluated by checking whether a counter value is
exactly zero. That is a genuine absence/zero test. The abstract machine
encoding therefore relies on a guard operation that the current positive
Tect input matcher does not provide. It is not a refinement of the existing
Tect execution semantics and must not be used as evidence that the present
language can implement a two-counter machine.

## Runtime occurrence identity invariants

The new `TokenFreshnessBoundary.lean` results establish the conditions under
which occurrence IDs behave as distinct runtime resources:

- `token_id_lt_nextTokenIdAfter`: every token in the initial entry pool has
  an ID below the cursor produced by `nextTokenIdAfter`.
- `freshenOutputs_id_lower_bound`,
  `freshenOutputs_id_lt_advanced_cursor`, and
  `freshenOutputs_ids_nodup`: one output application receives a contiguous,
  non-overlapping sequence of IDs beginning at the cursor.
- `produce_preserves_runtime_identity_invariant`: if the input pool has
  unique occurrence IDs and all IDs are below the cursor, producing outputs
  preserves both properties.
- `matchInputs_preserves_pool_identity_invariant`: a successful match
  preserves uniqueness and the cursor bound for the residual pool.
- `stepConfiguration_preserves_runtime_identity_invariant` and
  `runFuel_preserves_runtime_identity_invariant`: the invariants hold on all
  successors and bounded frontiers once they hold initially.
- `initial_runFuel_preserves_runtime_identity_invariant`: in particular,
  the result holds when the entry contract's seed IDs are unique.

The initial uniqueness condition is explicit. The current formal
`Program.WellFormed` predicate does not require unique IDs in arbitrary
hand-constructed input contracts or runtime states. This development proves
preservation from a valid seed; it does not claim that every possible
`State` is valid, nor that the Rust frontend/runtime has been refined to
these invariants.

This uniqueness invariant now supports a checked multi-input count
characterization in `TokenCountBoundary.lean`. With globally unique runtime
occurrence IDs, every selected requirement spends exactly one occurrence of
its artifact, including constants that remain physically in the pool but are
excluded from later matching by the used-ID set. The invariant is preserved
from a valid entry seed, although arbitrary hand-constructed states are not
required to satisfy it by `Program.WellFormed`.

## Exact artifact-absence guard obstruction

`PositiveGuardBoundary.lean` formalizes a direct guard encoding: a function
is eligible exactly when a designated artifact is absent from the available
pool. The theorem `no_exact_artifact_absence_guard` rules this out for the
existing positive input matcher. If the function is eligible while the
artifact is absent, appending an occurrence of that artifact cannot disable
the function, by token-extension monotonicity. An exact absence guard would
have to become false.

This is a scoped result about using function eligibility itself as an exact
absence test. It does not rule out every indirect encoding, nor does it
establish that lambda calculus can or cannot be simulated by some other
combination of graph structure, token multiplicity, and execution paths.

## Constructive closure-layout attempt

`ClosureEncodingBoundary.lean` tests a concrete candidate representation:
a closure environment is serialized as adjacent pairs consisting of a
variable-slot token and a closure-site token. Two layouts can encode different
adjacent pairings while preserving the ordered token subsequence for every
artifact. The existing projection theorem then guarantees corresponding
successors at every finite execution depth.

The result rules out cross-artifact interleaving as a way to associate
environment slots with closure values. It does not rule out representations
that encode bindings within one artifact sequence, nor does it provide a
complete closure representation or beta-step simulator. Those remain open
constructive obligations.

## Substitution free-variable preservation

`SubstitutionLaws.lean` proves a general free-variable containment theorem
for the implemented capture-avoiding substitution: every free variable in
the result is already free in either the input term or the replacement.
The proof handles shadowing, unused substitution targets, non-capturing
binders, and the fresh-binder alpha-renaming branch. This module isolates the free-variable invariant. Substitution composition
and unrestricted alpha-equivalence compatibility are established separately
in `SubstitutionCompositionAlpha.lean` and
`SubstitutionAlphaSourceCompatibility.lean`.

## Beta-reduction name containment

`BetaProperties.lean` lifts substitution's free-variable containment
result through compatible beta reduction. Every free variable in a reduct
must occur somewhere in the source term's syntax, including as a binder
name. The file now also proves `Beta.freeVariables_subset`: every free variable
in a beta reduct was already free in the source term. The contraction case
uses the exact substitution equation; the application and abstraction cases
lift the result through compatible reduction contexts.

## Alpha-invariance of compatible beta reduction

`AlphaSubstitution.lean` defines depth-aware de Bruijn instantiation.
The operation shifts the argument under nested binders, replaces the index
bound by the eliminated abstraction, and decrements indices referring to
binders outside it. The module proves well-scopedness and the correspondence
between named capture-avoiding substitution and instantiation under arbitrary
outer environments.

`AlphaBeta.lean` defines the normalized compatible beta relation.
`beta_to_alphaBeta` maps every named step into that relation, while
`alphaBeta_lifts_to_named` reconstructs a named step from any named
representative of the same normalized source.

`BetaAlphaCompatibility.lean` combines those directions to prove
`beta_respects_alpha_equivalence`: every compatible one-step reduction
from a term has a corresponding reduction from any alpha-equivalent source,
with alpha-equivalent contracta. The theorem covers root contractions,
function-position reductions, argument-position reductions, and reductions
beneath abstractions. `BetaMulti` and
`betaMulti_respects_alpha_equivalence` extend this result to finite
reduction sequences.

The regression examples cover the asymmetric capture-avoidance case and a
beta argument referring to an enclosing lambda binder beneath a nested
abstraction. This closes the full alpha-invariance proof obligation; it does
not supply a Tect evaluator or establish computational universality.

## Exact suffix-append behavior of matching

The matcher boundary now includes `matchInputs_append_preserves_result`.
When a match succeeds on an available prefix, adding any suffix leaves the
chosen prefix occurrences, expansion flag, and constant-use IDs unchanged.
The suffix is preserved at the end of the residual pool. This strengthens
the earlier success-monotonicity theorem: it characterizes the complete
successful match result, not only its success bit.

A second candidate strategy is a single closure token identified by its
static abstraction site. `ClosureEncodingBoundary.lean` defines closures
with explicit environments and proves that a site-only token collapses
closures with different captures. It also proves that single-input eligibility
is invariant under changes to runtime occurrence IDs and cardinality when
the site is fixed. Thus neither a site-only token nor those metadata fields
supply the missing environment. This still leaves open encodings that store
environment data in additional tokens with a different association mechanism.

The projection argument is now stated generically as
`runFuel_preserves_configuration_projection`: for any program, two
pairwise-related initial frontiers remain pairwise related after any finite
number of transitions. This is stronger than the closure example and
formalizes the complete finite-depth observational boundary for
cross-artifact interleaving.

## Exact substitution free-variable equation

The substitution development now proves
`substitute_free_variables_iff`: a name is free after substituting (s)
for (x) in (t) exactly when either it was already free in (t) and is
not (x), or it is free in (s) and (x) was free in (t). The proof
separately establishes preservation of unaffected free variables and
inclusion of replacement free variables, including under capture-avoiding
binder renaming.

This is the standard free-variable characterization, not the substitution
composition law. Composition modulo alpha-equivalence and compatibility of
substitution with alpha-equivalence are now proved in separate files.

## Substitution composition under explicit freshness

`SubstitutionComposition.lean` introduces
`BinderSafeReplacement`: the names in the original term, including binders,
must not occur free in either replacement. Under this conservative condition,
`substitute_same_variable_composition` proves:

`[x := second] ([x := first] term) = [x := [x := second] first] term`.

The side condition makes this a structural equality and avoids conflating
substitution composition with alpha-renaming. The separate
`SubstitutionCompositionAlpha.lean` development removes these restrictions
modulo alpha-equivalence: it proves same-variable composition without
freshness conditions and the distinct-variable composition law under only
the standard requirement that the second variable is not free in the first
replacement.

## Alpha-equivalence under contexts

`AlphaEquivalenceContext.lean` proves a general environment-extension
property for de Bruijn normalization. Alpha-equivalent terms remain
alpha-equivalent beneath any additional binder environment. The file also
proves congruence under application and abstraction contexts and lifts
fresh-binder renaming to arbitrary surrounding environments.

These results establish context stability of alpha-equivalence. The
unrestricted compatibility of capture-avoiding substitution with alpha-
equivalence is proved separately in
`SubstitutionAlphaSourceCompatibility.lean`. The depth-aware form of
that substitution correspondence is developed in
`AlphaSubstitution.lean` for the beta-reduction proof.

The composition development also includes
`substitute_distinct_variable_composition`, a structural equality under
conservative binder-safety assumptions, and
`substitute_distinct_variable_composition_alpha`, which proves the same
law modulo alpha-equivalence with only distinct variables and the standard
non-capture condition.

## Substitution and alpha-equivalence compatibility

`SubstitutionAlphaCompatibility.lean` proves
`substitute_respects_alpha_equivalent_replacement`: replacing a variable
with either of two alpha-equivalent terms produces alpha-equivalent results,
provided neither replacement can be captured by a binder in the source term.
The proof uses the application and abstraction congruence results and avoids
binder renaming by making the freshness condition explicit.

This is the earlier restricted replacement-side result. The subsequent
`SubstitutionAlphaSourceCompatibility.lean` development proves unrestricted
compatibility for alpha-equivalent source terms, replacement terms, and both
arguments simultaneously, without binder-freshness side conditions.

## Substitution compatibility with source-side alpha-renaming

`SubstitutionAlphaSourceBoundary.lean` proves
`substitute_preserves_fresh_binder_alpha_renaming`. When the substitution
target differs from both binder names, and the replacement is safe for the
original binder and all binders in the body, substituting into either side of
a fresh binder renaming produces alpha-equivalent terms.

The proof establishes that renaming the enclosing binder commutes with
substitution under these conditions and that substitution does not introduce
a name that would invalidate the fresh-binder choice. The general
`SubstitutionAlphaSourceCompatibility.lean` development now proves
`substitute_respects_alpha_equivalent_source`,
`substitute_respects_alpha_equivalent_replacement_unrestricted`, and
`substitute_respects_alpha_equivalent_source_and_replacement`. These cover
arbitrary alpha-equivalent source and replacement terms without binder-safety
side conditions. The proof relates named capture-avoiding substitution to a
substitution operation on de Bruijn-normalized terms; differing fresh-name
choices therefore produce the same alpha-normal form.

## Count-based matcher abstraction: multi-input characterization

`TokenCountBoundary.lean` defines `artifactOccurrenceCount`,
`artifactSupply`, and `artifactDemand`. It proves
`artifact_supply_decrements_for_selected_unique_id`: when runtime occurrence
IDs are globally unique, filtering a selected ID decreases exactly one
artifact's supply count. This captures the matcher's constant rule: constants
remain in the physical pool, but the used-ID set makes the selected
occurrence unavailable to later requirements.

The theorem `eligibleArtifactMatch_respects_artifact_supply` proves that,
under globally unique IDs in both pools, equal per-artifact supply counts
imply equal multi-input success/failure, independent of concrete IDs and
token interleaving. The count-only model
`countBasedArtifactMatch` is then shown equivalent to the concrete
first-match matcher, and
`countBasedArtifactMatch_iff_count_capacity` characterizes that model.

The resulting theorem `matchInputs_success_iff_artifact_count_capacity`
states that, for a pool with globally unique runtime IDs, an arbitrary
multi-input contract matches exactly when every artifact's demand count is
at most its supply count and every demanded artifact is declared. Requirement
IDs and cardinalities do not enter these counts or the success condition.

This is a success/failure characterization only. Within-artifact order can
still affect which occurrence is selected, the expansion flag, and the
residual match result when cardinalities differ. The unique-ID assumption is
substantive: duplicate runtime IDs can cause filtering one selected ID to
exclude multiple physical tokens, so per-artifact counts alone are then
insufficient. The current formal well-formedness predicate does not impose
uniqueness on every possible hand-built state; runtime preservation from a
valid entry seed is proved separately.
