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
- `Tect.lean`: public import entry point.

## Proof boundary

The counter-machine module formalizes the fixed abstract primitives required
by the two-counter construction: increment, and conditional decrement with a
zero test. Its `runFuel` result distinguishes a halted machine from one whose
execution merely exhausted the supplied bound.

This commit establishes the machine semantics and local instruction lemmas.
It does not yet prove a translation from Tect source programs to machines, a
Turing-machine-to-two-counter reduction, or refinement of the Rust simulator.
Those are separate proof obligations and must not be inferred from the
instruction definitions alone.
