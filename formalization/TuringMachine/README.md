# Two-counter machine boundary study

This directory contains an intermediate two-counter-machine model. It is not
a formalization of a Turing machine and does not establish that Tect is
Turing-complete.

## Current contents

- `CounterMachine.lean` defines a deterministic two-counter machine with
  increment, conditional decrement/zero-test, and halt instructions. It also
  defines bounded execution and proves local instruction-step properties.
- `CounterMachineEncoding.lean` translates each machine label into an
  abstract graph function with branch-specific successors. It proves
  one-step correspondence and finite-fuel execution correspondence between
  the abstract encoding and the source two-counter machine.

## Outstanding obligations

The current theorems establish correctness only between two abstract Lean
models. They do not prove that parsed Tect source or the Rust engine realizes
the encoding. The formalization also lacks a machine-checked reduction from
Turing machines to two-counter machines (or a precisely stated, reviewed
external theorem dependency).

Accordingly, no claim of Tect computational universality or Turing
completeness follows from the current files. A complete result requires the
missing reduction and a refinement argument connecting the abstract encoding
to actual Tect semantics.
