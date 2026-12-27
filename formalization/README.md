# Tect formalization

This directory contains a Lean 4 specification of Tect's language-level model
and execution semantics. It is deliberately independent of the Rust
implementation and has no application-specific token vocabulary.

## Build

Install Lean using [elan](https://github.com/leanprover/elan), then run:

```sh
cd formalization
lake build
```

The Lean version is pinned in `lean-toolchain`. The project currently uses
Lean's standard library only; it does not depend on Mathlib.

## Scope

The formalization models:

- artifact declarations and their kinds (`constant`, `variable`, `error`);
- token identities and cardinalities (`unitary`, `collection`);
- function contracts with alternative output branches;
- groups and an ordered flow of function references;
- the cumulative token pool shared by successive flow steps;
- persistent constants, consumable variables/errors, and collection-triggered
  expansion;
- branching execution and the preservation of a pool when a step cannot run.

The initial execution state is explicit. Determining initial external tokens
from source files, resolving imports, parsing `.tect` syntax, diagnostics, and
graph provenance are compiler/frontend concerns and are not silently folded
into the core transition rule.

The Rust engine is the implementation reference. Where its behavior is more
specific than the compact mathematical model, the specification documents the
boundary rather than inventing new language syntax.

## Layout

- `Tect/Core/Types.lean`: language entities and program structure.
- `Tect/Semantics/Execution.lean`: token matching, function execution, and
  ordered program evaluation.
- `Tect/Properties/Execution.lean`: general properties proved about the
  semantics.
- `Tect.lean`: public import entry point.
