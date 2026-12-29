# Collection expansion and logical invocation semantics

This document specifies Tect's **static architectural model** of collection
expansion. It does not introduce source syntax or component execution.

## 1. Scope and terminology

Tect describes components through contracts and analyzes their dependencies.
It does not read artifact values, call component implementations, render
outputs, or observe operational success and failure.

The following concepts are distinct:

- A **function** is a static component definition and its contract.
- An **artifact occurrence** is an abstract identity used to distinguish
  occurrences while analyzing a path. It does not contain an artifact value.
- A **collection instance** is one abstract collection occurrence associated
  with a producer application, output branch, and artifact.
- A **logical invocation** is one application of a function contract to a
  particular set of abstract input occurrences.
- An **expansion group** identifies the related logical invocations derived
  from the same collection-input expansion.

A logical invocation is a representation. It has no running, completed,
blocked, or failed lifecycle.

## 2. Collection identity

A collection instance is scoped to one logical producer application, one
output branch, and one artifact output. Two applications of the same producer
function create distinct collection instances. Different branches also create
distinct instances.

A static collection source is not itself a collection instance. The source
keyed by producer function, branch, and artifact identifies a possible
collection-producing contract. It does not identify a particular application
of that producer in an analysis path.

Occurrences from distinct collection instances are never aggregated merely
because their artifact declarations are equal.

## 3. Input binding and expansion

The cardinality marker [Symbol] is Tect's collection form. It is not a
general-purpose list type and does not declare a member count.

Input cardinality determines how a collection is bound:

- A collection-valued input receives the collection as a whole. It does not
  expand into one logical invocation per member.
- A unitary input matched against a collection-valued occurrence triggers
  expansion. Each logical invocation receives one member from that collection.
- Ordinary unitary inputs matched alongside collection inputs are shared by
  reference across the sibling logical invocations. The analyzer does not
  duplicate the ordinary artifact occurrence.

How several collection dimensions combine is written between the inputs of the
function signature, and parentheses group:

- `A * B` is a product: every combination of members. For sizes n1, ..., nk the
  count is N = n1 * ... * nk. Members are reused across applications.
- `A ~ B` pairs members by position, so every operand must have the same size n
  and the count is n. Known unequal sizes are an error.
- `(A ~ B) * C` pairs A with B and takes every pair with C: n * m applications.
- A comma separates independent inputs. Mixing `*` and `~` at one level needs
  parentheses.

An empty dimension yields zero combinations. Zero expansion dimensions yield
one ordinary logical invocation. A single expanding dimension needs no operator,
and inputs that are not collection-valued take no part in the combination.

Reusing a member across applications is a deliberate departure from
consume-once, so it must be visible: `*` says so, and two or more expanding
items that nothing combines are reported as `implicit-product` and read as a
product. The operators are defined once, in `server/src/combine.rs`.

### Repeated requirements

Tect requires distinct artifact occurrences for distinct input slots.
Consequently, one collection occurrence cannot satisfy two unitary input
requirements merely because it contains multiple members. Repeated inputs of
the same artifact kind require distinct matching collection occurrences.
The analyzer must not estimate such a case as a Cartesian product with
replacement, nor reinterpret one collection as multiple collection instances.

The planner rejects duplicate collection-instance bindings. The static
estimator reports repeated artifact dimensions as unresolved unless the
architecture can establish distinct collection sources and their cardinalities.

This preserves the same distinct-occurrence rule used by ordinary token
matching.

## 4. Output grouping and branches

When a function is expanded, its sibling logical applications belong to one
expansion group. For a selected output branch, unitary outputs of that expanded
function represent the collection of corresponding logical results. This is
the collection-producing effect already represented by the analyzer's
expanded-function semantics.

An explicitly collection-valued output remains collection-valued. Tect does
not infer nested collection types or flatten a collection-valued output merely
because its producer is expanded.

Output branches remain alternative architectural outcomes. The analyzer
explores each branch as an independent analysis path; it does not execute a
component or observe which branch a real implementation selects. Branch
provenance is retained, and collections from separate branches are not merged.

## 5. Exact, symbolic, and unresolved analysis

A cardinality can be exact only when the relevant collection source is
unambiguous and its size is known.

Expansion analysis distinguishes:

- **Exact**: every dimension has one established source and a known size, and
  the product fits in the supported integer range.
- **Symbolic**: the source is unambiguous, but one or more sizes are unknown.
- **Ambiguous**: one or more input dimensions have multiple possible
  collection-producing sources.
- **Repeated input**: repeated requirements cannot be resolved without
  violating the distinct-occurrence rule.
- **Overflow**: all sizes are known, but their product is not representable.

An unknown cardinality is not zero. An ambiguous source is not a set of
collections that may be combined automatically.

The --collection-size build option supplies analysis metadata keyed by
producer function, output branch, and artifact. It does not provide artifact
values, create source-language declarations, or establish that a specific
producer application occurred.

## 6. Fan-out, repetition, and nesting

A collection's members are consumed like any other variable: two different
functions expanding over, or taking, the same collection compete for it and the
checker reports a conflict. One function applied once per member does not
conflict with itself.

A later logical application of a producer creates a distinct collection
instance. It does not retroactively enlarge an earlier collection.

Nested collection expansion is possible only when the downstream input
contracts and the collection instances establish the relevant dimensions.
The analyzer must preserve each collection's producer and branch provenance
rather than combine all collections of the same artifact kind.

## 7. Planner responsibilities

The invocation planner enumerates logical input bindings when abstract
collection instances and their member occurrence identities are available.
It is lazy and does not materialize the full Cartesian product.

The planner does not:

- read or store concrete artifact values;
- invoke component implementations;
- schedule work;
- assign execution statuses;
- report component failures.

The planner's output is an architectural representation of possible
component applications. Static estimates remain separate from enumerated
logical bindings when member identities are unavailable.

## 8. Complexity model

Let:

- V be the number of static function nodes;
- E be the number of static dependency and control-flow edges;
- n_j be the cardinality of collection dimension j;
- D be the number of distinct collection dimensions;
- M be the number of input contract slots;
- Q be the number of candidate consumers indexed by current output kinds;
- T be the abstract token-pool size;
- K_in and K_out be the total input and output contract slots.

The current implementation has these expected costs:

| Operation | Expected complexity |
| --- | --- |
| Build consumer and collection-source indexes | O(K_in + K_out) |
| Build static dependency edges | O(K_out + E), after indexing |
| Traverse the static graph representation | O(V + E) |
| Match one consumer's inputs | O(T + M), including index construction |
| Discover and probe successors for one output branch | O(P + Q(T + M)), where P is the branch output count |
| Enumerate Cartesian combinations | O(D * product(n_j)) |
| Calculate a Cartesian combination count | O(D) |

Successor probing clones the abstract token pool for each candidate. Its
temporary memory and copy cost are O(QT) per output branch.

Cartesian enumeration has an output-size lower bound: if every logical
combination is required, each combination must be visited. The planner keeps
only the dimensions, current indices, and current logical binding rather than
allocating the entire product.

These are costs of architectural analysis and logical binding enumeration.
They are not measurements of component execution.

## 9. Compatibility

The collection marker, function contracts, and source language remain
unchanged. This specification clarifies the static meaning of existing
cardinality and invocation concepts; it does not add a runtime or a new
execution command.
