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

The Lean project uses the standard library only.

## Layout

- `Tect/Core/Types.lean`: language entities and the resolved program structure.
- `Tect/Semantics/Execution.lean`: token matching, production, branching, and
  the current ordered-flow evaluator.
- `Tect/Properties/Execution.lean`: proved properties of that evaluator.
- `Tect/Refinement/RustEngine.lean`: normalized Rust token-pool view and the
  currently established single-input matcher bridge.
- `Tect/Universality/CounterMachine.lean`: deterministic two-counter machine
  semantics, bounded execution, and instruction-level correctness lemmas.
- `Tect/Universality/CounterMachineEncoding.lean`: translation of machine
  instructions into abstract function nodes with branch-specific continuations,
  with a proved one-step and finite-fuel execution correspondence.
- `Tect.lean`: public import entry point.

## Proof boundary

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
