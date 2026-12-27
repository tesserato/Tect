# Tect formalization

This directory contains a Lean 4 specification of Tect's language-level model
and execution semantics. It is deliberately independent of the Rust
implementation and has no application-specific token vocabulary.

## Build

Install Lean using [elan](https://github.com/leanprover/elan), then run:

```sh
cd formalization
lake update
lake build
```

The Lean version is pinned in `lean-toolchain`. The project currently uses
Lean's standard library only; it does not depend on Mathlib.

## Scope

The formalization models:

- artifact declarations and their kinds (`constant`, `variable`, `error`);
- token identities and cardinalities (`unitary`, `collection`);
- function contracts with alternative output branches;
- groups and an ordered, source-aware flow of function invocations;
- initial external tokens seeded from the first flow invocation in each file;
- the cumulative token pool shared by successive flow steps;
- persistent constants, consumable variables/errors, and collection-triggered
  expansion;
- branching execution and the preservation of a pool when a step cannot run.

The model describes Tect generically. Artifact names and function names in
individual architectures are data in a `Program`, not part of the formal
language definition.

## Layout

- `Tect/Core/Types.lean`: language entities and resolved program structure.
- `Tect/Semantics/Execution.lean`: input matching, initial-state seeding,
  function execution, branching, and ordered program evaluation.
- `Tect/Properties/Execution.lean`: general properties proved about the
  semantics.
- `Tect.lean`: public import entry point.
- `SEMANTICS.md`: explanation of the formal model and its boundaries.

The Rust engine remains the implementation reference. The Lean model is a
specification, not yet a proof that the Rust implementation refines it. Such a
refinement claim would require a separately defined correspondence between
Rust engine states and Lean states.
