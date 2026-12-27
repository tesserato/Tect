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

## 7. Boundaries

The formalization describes the resolved program and its execution. Source
parsing, import discovery and cycle detection, source spans, graph nodes and
edges, origin tracking, and user-facing diagnostics remain separate compiler
and visualization layers. They can be specified separately without
complicating the core transition relation.

The Lean model is a specification, not a proof that the Rust implementation
refines it. Such a refinement claim would require a separately defined
correspondence between Rust engine states and Lean states.
