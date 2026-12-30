# Tect formalization

This directory contains a Lean 4 specification of Tect's language-level model
and execution semantics. It is deliberately independent of the Rust
implementation and uses no application-specific token vocabulary.

What is and is not claimed is listed in [CLAIMS.md](CLAIMS.md); Tect is not
claimed to be Turing complete.

The research tracks are kept separate from the core Tect formalization.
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
lake build
```

The Lean project uses the standard library only. Every module builds on
Lean v4.19.0 with no `sorry`. A lambda-calculus feasibility track that did not
compile was removed; it is in the git history before the commit that removed it.

## Core layout

- `Tect/Core/Types.lean`: declarations, branch contracts, a single main
  entry point, runtime state, and execution outcomes.
- `Tect/Semantics/Execution.lean`: input matching, fresh occurrence-ID
  allocation, branch production, successor inference, and bounded graph execution.
- `Tect/Properties/Execution.lean`: proved properties of matching,
  production, branching, and bounded execution.
- `Tect/Refinement/RustEngine.lean`: normalized Rust token-pool view and the
  still-limited single-input matcher bridge.
- `Tect/Semantics/ExpansionCount.lean`: `*` / `~` input expressions and the proof
  that the number of combinations is the size polynomial.
- `Tect/Semantics/Consume.lean`: sequential consumption of occurrences and the proof that the
  conflict check is sound and complete for it.
- `Tect/Properties/CostGrowth.lean`: cost polynomials, monotonicity in the sizes and the proof
  that the big-O report is a sound growth bound.
- `Tect/Properties/CostBound.lean`: the cost recursion and the proof that
  it bounds every execution.
- `Tect/Refinement/Combine.lean`: mirror of `server/src/combine.rs` (`count`, `at`, `prune`,
  `symbolic`) with correctness proofs and the Rust test vectors as `decide` examples.
- `Tect.lean`: public import entry point for the core formalization and both
  research tracks.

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
