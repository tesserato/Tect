# Tect formalization

This directory contains a Lean 4 specification of Tect's language-level model
and execution semantics. It is deliberately independent of the Rust
implementation and uses no application-specific token vocabulary.

## Build

Install Lean using [elan](https://github.com/leanprover/elan), then run:

```sh
cd formalization
lake update
lake build
```

The Lean project uses the standard library only.

## Layout

- `Tect/Core/Types.lean`: declarations, branch contracts, a single main
  entry point, runtime state, and execution outcomes.
- `Tect/Semantics/Execution.lean`: input matching, fresh occurrence-ID
  allocation, branch production, successor inference, and bounded graph execution.
- `Tect/Properties/Execution.lean`: proved properties of matching,
  production, branching, and bounded execution.
- `Tect/Refinement/RustEngine.lean`: normalized Rust token-pool view and the
  still-limited single-input matcher bridge.
- `Tect/Universality/CounterMachine.lean`: deterministic two-counter machine
  semantics, bounded execution, and instruction-level correctness lemmas.
- `Tect/Universality/CounterMachineEncoding.lean`: translation of machine
  instructions into abstract function nodes with branch-specific successors,
  with proved one-step and finite-fuel execution correspondence.
- `Tect/Universality/LambdaCalculus.lean`: named untyped lambda terms,
  capture-avoiding substitution, compatible beta reduction, and basic
  identity, constant-function, and higher-order reduction examples.
- `Tect/Universality/TectExpressiveness.lean`: proved properties of branch
  construction and explicit continuation semantics.
- `Tect/Universality/LambdaEncodingBoundary.lean`: checked dual-rail guard
  examples showing how branch-specific route artifacts and token availability
  enable one downstream continuation and reject the other.
- `Tect/Universality/TokenMatchingBoundary.lean`: checked properties showing
  that empty contracts are unconditionally executable and non-empty contracts
  cannot match an empty pool.
- `Tect/Universality/TokenMultiplicityBoundary.lean`: checked examples of
  occurrence multiplicity, including the non-reuse of a constant occurrence
  within one input match.
- `Tect/Universality/TokenRepresentationBoundary.lean`: proved limits on
  token metadata: contract occurrence IDs never affect matching, while
  runtime IDs/cardinalities do not affect single-input eligibility.
- `LAMBDA_FEASIBILITY.md`: scope and findings of the attempt to encode
  lambda calculus using the existing Tect model.
- `Tect.lean`: public import entry point.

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
distinctly. A bounded run reports `incomplete` while any path still has a
ready function; fuel exhaustion is never reported as successful termination.
Cycles are allowed by the transition relation.

Tect's `[Symbol]` collection marker is retained as cardinality/expansion
metadata, not a general-purpose list type. The current Rust simulator marks
a consumer as expanded and carries that metadata to its outputs; it does not
execute a separate consumer invocation for every member of an abstract
collection. That operational expansion remains a separate implementation
obligation.

## Counter-machine proof boundary

The counter-machine modules formalize a restricted primitive library:
increment, and conditional decrement with a zero test. They map each machine
label to one abstract Tect function; machine labels become function identities,
and zero/positive outcomes become distinct output branches with distinct
successors. The Lean correspondence theorem proves that this encoding
preserves each machine step and every finite-fuel run.

This is not yet a proof that parsed Tect source or the Rust engine implements
that abstract encoding. It also does not yet include a machine-checked
Turing-machine-to-two-counter reduction. The two-counter universality result
must not be claimed as fully proved until that reduction (or an explicit,
reviewed external theorem dependency) is included.

## Lambda-calculus feasibility boundary

The branch-construction layer explores every declared output branch. However,
inferred continuation eligibility depends on whether a destination's complete
input contract matches the runtime token pool. The dual-rail guard theorems
show that a branch-specific route artifact combined with exactly one of two
guard tokens can enable one continuation and reject the other.

The token-matching boundary proofs show that input contracts are positive
requirements. An empty contract always matches; a non-empty contract cannot
match an empty pool. There is no direct input-contract form for “this artifact
must be absent”. Token multiplicity is also significant: one runtime
occurrence cannot satisfy two repeated requirements, and even a constant
occurrence cannot be reused within one match because its ID is marked used.

The representation boundary proofs establish that contract occurrence IDs
never affect matching, for contracts of any size. For a single required input,
eligibility depends only on whether the pool contains a token with the
required artifact and whether that artifact is declared. Runtime occurrence
IDs and cardinalities do not affect that single-input eligibility test. This
does not generalize to arbitrary multi-input contracts: runtime occurrence
IDs enforce distinctness across requirements, and cardinality can trigger
collection expansion.

These facts constrain possible encodings of environments and variable
occurrences. Any representation based on token multiplicity must respect
occurrence identity and consumption; any absence-test encoding must maintain
a positive guard invariant across all transitions. They are local properties,
not a complete lambda evaluator or an unrestricted impossibility theorem.
See [LAMBDA_FEASIBILITY.md](LAMBDA_FEASIBILITY.md) for the remaining proof
obligations.
