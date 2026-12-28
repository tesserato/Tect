# Tect execution semantics

## 1. Program and entry point

A resolved program consists of artifact declarations, logical groups, and
function definitions. Exactly one root-level function named `main` is the
entry point. Imported files contribute declarations and functions but do not
provide additional entry points.

The initial external token pool is seeded from `main`'s input contract. No
source-order list of function invocations exists.

A function has an input contract and zero or more alternative output branches.
Each output branch contains its produced artifacts and may name a `next`
function. A `next` target is attached to the branch because different
outcomes of one function can require different continuations.

## 2. Successor selection

Data dependencies are inferred from contracts, independent of source order.
An inferred successor must consume at least one artifact produced by the
current output branch and its complete input contract must be available in the
current token pool. All eligible successors are explored as alternatives.

An explicit branch `next` constrains control continuation to its target.
It does not erase the data-dependency relation between the branch's produced
artifacts and other functions; those dependencies remain part of the static
architecture. When `next` is absent, eligible inferred successors determine
continuation. Absence of `next` alone does not mean termination.

## 3. Cumulative token pool

A runtime state contains the complete pool of currently available tokens.
For a state (S), function (f), and selected output branch (O), the
high-level transformation is:

```text
S' = (S - consumable inputs of f) + O
```

A matched `variable` or `error` occurrence is removed. A matched
`constant` occurrence remains available and is recorded as used. Repeated
requirements must match distinct token occurrences. Unmatched tokens remain
available. Every production assigns fresh occurrence IDs; contract IDs identify
declaration slots and are not reused for new runtime occurrences.

## 4. Cardinality and expansion

`[Symbol]` marks a collection-valued contract. It is not a general-purpose
list type and does not declare a member count. A unitary input matched against
a collection-valued output can trigger expansion semantics.

A collection instance is scoped to one producer invocation and output branch.
Occurrences from separate producer invocations are not implicitly aggregated.
For a consumer whose unitary input requirements are matched against collection dimensions of sizes `n1`, `n2`, ..., `nk`,
the operational expansion is the Cartesian product, with
`n1 * n2 * ... * nk` invocations. An empty dimension yields no invocations.

The current architecture analyzer does not execute components or inspect their
data, so it cannot discover concrete collection sizes. It reports symbolic
expansion when sizes are unavailable and can calculate a concrete estimate
when a host supplies unambiguous cardinality metadata keyed by producer,
output branch, and artifact kind. The abstract Lean model formalizes Cartesian
combination counts; it does not claim that the current Rust analyzer executes
one concrete invocation per member.

The normative details are in [COLLECTION_EXPANSION.md](COLLECTION_EXPANSION.md).

## 5. Cycles and bounded analysis

The small-step semantics permits cycles. Execution explores a frontier of
configurations; it does not assume that every graph terminates. A bounded
analysis distinguishes a settled frontier (all paths completed or blocked)
from an incomplete frontier (at least one path remains ready when the budget
is exhausted). Fuel exhaustion is not a termination proof.

## 6. Counter-machine interpretation

The separate universality model equips two abstract counter resources with
fixed increment and conditional decrement/zero-test primitives. Its encoding
maps machine labels to function nodes and branch outcomes to branch-specific
`next` targets. The Lean development proves instruction-level and finite-fuel
simulation for that abstract encoding.

It does not yet prove that the Rust parser, graph builder, or engine realizes
the encoding, nor does it provide the Turing-machine-to-two-counter reduction.
Those claims remain explicit proof obligations.
