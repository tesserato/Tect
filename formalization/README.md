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
  construction, plus a token-gated continuation example demonstrating
  state-dependent successor eligibility.
- `Tect/Universality/LambdaEncodingBoundary.lean`: concrete Lean proofs
  that a downstream continuation is enabled or disabled by token availability.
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

The lambda-calculus module formalizes the source calculus and representative
beta reductions. The current semantics constructs every declared output
branch, but inferred continuation eligibility depends on whether the
destination's complete input contract matches the runtime token pool. The
guarded-continuation proof demonstrates this state-dependent gating. It does
not establish a deterministic conditional evaluator: every output branch is
still explored, so a candidate encoding must rule out spurious observable
results across all paths.

The runtime also has no first-class closure value or runtime substitution
operation. These are obstacles to a direct compositional encoding, not an
unrestricted impossibility proof. See [LAMBDA_FEASIBILITY.md](LAMBDA_FEASIBILITY.md)
for the precise scope and remaining proof obligations.
