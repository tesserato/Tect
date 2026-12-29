# Tect architectural-analysis semantics

## 1. Program and entry point

A resolved program consists of artifact declarations, logical groups, and
function definitions. Exactly one root-level function named main is the
entry point. Imported files contribute declarations and functions but do not
provide additional entry points.

The analyzer seeds its abstract input pool from the main function's input
contract. It does not construct an ordered source-code execution list.

A function has an input contract and zero or more alternative output branches.
Each output branch contains its produced artifacts and may name a next
function. A next target belongs to the branch because different architectural
outcomes can have different continuations.

## 2. Dependency and successor analysis

Data dependencies are inferred from contracts, independent of declaration
order. A potential inferred successor must consume at least one artifact
produced by the current output branch and have its complete input contract
available in the current abstract pool.

An explicit branch next constrains the analyzed continuation to its target.
It does not erase the static data-dependency relation between the branch's
outputs and other functions.

When next is absent, eligible inferred successors are explored. Absence of
next alone does not mean termination.

A variable or error is consumed once. If two different eligible successors of
one pool both need the same non-constant artifact and the pool holds too few
occurrences for both, the design has a conflict and the checker reports an
error. A choice between continuations is written as alternative output
branches of the producer, not as two consumers of one token. Constants are
never consumed, and a branch with an explicit next is a deliberate choice, so
neither conflicts.

## 3. Abstract occurrence pool

The analyzer maintains an abstract pool for each explored path. The pool
distinguishes artifact occurrences and their origins so that contract matching
does not conflate different applications of the same function definition.

For an abstract pool S, function contract f, and selected output branch O, the
transition is:

    S' = (S - consumable inputs of f) + O

A matched variable or error occurrence is removed. A matched constant remains
available and is recorded as used. Repeated requirements must match distinct
artifact occurrences. Unmatched occurrences remain available. Each abstract
production receives a fresh occurrence identity; this identity is not an
artifact value or a concrete runtime token.

A failed match leaves the pool unchanged. It is an analysis result about
whether the architecture's contracts can be satisfied, not an observed
component failure.

## 4. Cardinality and logical expansion

[Symbol] marks a collection-valued contract. It is not a general-purpose
list type and does not declare a member count.

A unitary input matched against a collection-valued occurrence can trigger
expansion. The resulting logical invocations represent the consumer contract
applied to the collection's member occurrences. A collection-valued input
receives the whole collection and does not expand.

A collection instance is scoped to one logical producer application and
output branch. Occurrences from distinct applications or branches are not
implicitly aggregated. Ordinary unitary inputs alongside expansion dimensions
are shared by reference across sibling logical invocations.

Distinct input slots must bind distinct artifact occurrences. One collection
occurrence cannot satisfy two repeated input requirements. When the analyzer
cannot establish distinct collection sources for repeated requirements, its
expansion estimate remains unresolved rather than reporting a product with
replacement.

The full binding and cardinality rules are specified in
COLLECTION_EXPANSION.md.

## 5. Branches and bounded analysis

Each output branch is an alternative architectural outcome. The analyzer
explores branches as independent abstract paths. It does not call the
represented component, observe its behavior, or determine which branch a
real implementation would select.

The small-step analysis model permits cycles. Bounded analysis distinguishes
a settled frontier from an incomplete frontier. A repeated abstract state is
explored once and reported as a loop warning: the analysis stays complete, and the
loop is not evidence of termination. An exhausted analysis budget leaves the result
incomplete; it is not evidence
that the architecture terminates.

A blocked path means that the analyzer cannot establish a required contract
binding or continuation. It does not mean that a component was invoked and
failed.

## 6. Counter-machine interpretation

The separate universality model equips two abstract counter resources with
fixed increment and conditional decrement/zero-test primitives. Its encoding
maps machine labels to function nodes and branch outcomes to branch-specific
next targets.

The Lean development proves instruction-level and finite-fuel simulation for
that abstract encoding. It does not prove that Tect components execute these
operations, nor does it establish that the Rust parser, graph builder, or
analyzer realizes the encoding. Those are separate proof obligations.
