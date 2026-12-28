# Tect execution model

## 1. Language entities

A resolved Tect program contains artifact declarations, group declarations,
function definitions, and an ordered flow of function invocations. Each flow
invocation retains its source-file identity.

An artifact declaration has an identifier, a name, and one of the three
language-defined kinds:

- `constant`
- `variable`
- `error`

A function definition has an input list and zero or more output branches.
Each output branch is a collection of tokens. The branches are alternatives:
one invocation creates one successor pool per declared branch. A function
with no output branches has one successor containing its post-input pool.

The model retains token occurrence identifiers and cardinality. Contracts are
matched by artifact identifier, as in the Rust engine, rather than by token
occurrence identifier.

## 2. Initial state

The current Rust flow builder seeds the initial pool from the first flow
invocation encountered in each source file. The formalization represents
source-file identity on each flow step and derives the initial token list using
that same rule.

This makes initial external inputs part of the resolved-program semantics,
rather than an application-specific example supplied by the user.

## 3. Cumulative state

A runtime state contains the complete pool of currently available tokens.
It is not a message containing only the immediately preceding function's
outputs.

For a state (S), function (f), and selected output branch (O), the
high-level transformation is:

```text
S' = (S - consumable inputs of f) + O
```

Here subtraction is selective:

- a matched `variable` token is removed;
- a matched `error` token is removed;
- a matched `constant` token remains available and is recorded as used.

All unmatched tokens remain in the pool. Newly produced tokens are appended
to that same pool. Constants cannot satisfy two inputs in one invocation
unless two distinct occurrences are available.

## 4. Ordered flow and branching

The program's flow is an ordered list of function invocations. Each flow step
is applied to every active pool:

- if a function can match all its inputs in a pool, that pool advances;
- each alternative output branch creates an independent successor pool;
- if the function cannot execute on a particular pool, that pool is retained
  unchanged.

Consequently, a step can execute on some active pools while other pools
survive without executing it. The next flow step sees all resulting pools.

## 5. Cardinality and expansion

A unitary input matched against an available collection token marks the
consuming function as expanded. Outputs produced by an expanded function are
marked as collections. The expansion marker is part of the state and is
carried into successor pools.

This captures the collection/re-entry behavior implemented by the current
engine without introducing concurrency or a general-purpose scheduler.


## 6. Proved properties

The Lean development proves the following facts about the executable model:

- **Consumption rule:** matching a constant leaves the pool unchanged;
  matching a variable or error applies one occurrence erasure. A theorem for
  the single-input matcher connects this rule to the actual matching
  implementation and proves that constants are recorded as used.
- **Leftover preservation:** production appends outputs and preserves every
  previously available token. A failed function attempt leaves its pool
  unchanged.
- **Branch independence:** every successor has the original input pool plus
  only the adjusted outputs of its own branch. Branching preserves the
  expansion and used-constant metadata.
- **Cardinality:** outputs of a function not marked as expanded retain their
  declared cardinalities; outputs of an expanded function are collections.
- **Empty flow:** evaluating no flow steps leaves the active states unchanged.

These are proofs in Lean, not tests or comments. The proofs establish
properties of the definitions in this formalization. They do not yet establish
that the Rust implementation refines those definitions.

## 7. Rust refinement

The Rust engine stores available tokens in three vectors
(`variables`, `errors`, and `constants`), plus an origin map, expanded-node
set, and used-constant set. The Lean module
`Tect.Refinement.RustEngine` introduces a normalized `RustPoolView` and a
projection to the core `State`. The projection preserves the concatenated
token sequence and both metadata sets by construction.

The first refinement obligations are explicit:

- **Origin completeness:** every available Rust token has an entry in
  `token_to_origin_node`. The Rust matcher ignores a candidate without one,
  while the core semantics has no provenance map.
- **Occurrence identity:** token occurrence identifiers are unique in a pool.
  Rust excludes already-matched tokens by full token equality; the Lean
  matcher tracks occurrence identifiers. The two rules coincide under this
  invariant.
- **Requirement multiplicity:** each requirement must be matched by a distinct
  occurrence. A Rust bug in the previous implementation checked missing
  requirements only by artifact kind, allowing one occurrence to satisfy
  repeated requirements. The engine now records missing requirements during
  matching, and a regression test covers this case.
- **Kind partitioning:** Rust searches the vector corresponding to the
  requirement's artifact kind. The core model searches one list. A full
  simulation proof must establish that flattening the kind-specific vectors
  preserves candidate selection for each artifact.

The Lean development currently proves the representation projection and
connects the single-input core matcher to the kind-specific consumption rule.
It does **not** yet prove the arbitrary multi-input Rust matcher or the complete
ordered-flow simulation refines `Tect.Semantics.evaluate`. In particular,
the occurrence-identity and origin-completeness conditions must be established
for all states reachable from the analyzer and engine, not merely assumed.

## 8. Boundaries

The formalization describes the resolved program and its execution. Source
parsing, import discovery and cycle detection, source spans, graph nodes and
edges, origin tracking, and user-facing diagnostics remain separate compiler
and visualization layers. The current Lean model is a specification plus a
partial refinement interface; it is not yet a proof that the Rust
implementation refines the complete semantics.
