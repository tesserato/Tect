# Collection expansion and invocation semantics

This document specifies the operational meaning of Tect collection cardinality.
It does not introduce syntax or change function contracts.

## 1. Existing language surface

The `[Symbol]` form remains the collection/cardinality form already used by
Tect. It is not an ordinary list type and does not carry a declared length.
The number of members is a property of runtime data, not of the contract.
The current Tect engine analyzes architecture contracts and does not execute
components or receive their data. Therefore it cannot discover concrete member
counts by itself. Without host-supplied cardinality information, collection
sizes and expansion counts remain symbolic.

A function contract declares the kinds of artifacts a function consumes and
produces. It does not declare collection sizes.

## 2. Runtime identities

Execution distinguishes three identities:

- **Function identity** identifies a static function definition.
- **Invocation identity** identifies one concrete execution of that function.
- **Token occurrence identity** identifies one concrete runtime artifact.

A function definition may have many invocations. Different invocations must
not share mutable execution state merely because they refer to the same
function definition.

Each invocation records its function, exact input token occurrences, parent
invocation when applicable, and execution status.

## 3. Collection instances

At runtime, a collection instance is the set of member occurrences emitted by
one producer invocation and output branch. Collection membership is scoped to
that producer invocation and branch. Occurrences from separate producer
invocations are separate collection instances; they must not be implicitly
aggregated merely because their artifacts have the same declared kind.

The architectural analyzer can identify potential collection-producing
contracts, but cannot materialize these runtime instances or their members.
A host that knows concrete cardinalities may supply them as analysis metadata.
Such metadata is keyed by producer function, output branch, and artifact kind;
it does not change the Tect source program.

## 4. Expansion

When a consumer's unitary input requirements are matched against
collection-valued outputs, the runtime creates one consumer invocation for
each eligible member combination. Ordinary non-collection inputs are bound
according to the existing input matching rules.

For a consumer with collection-derived input dimensions from instances of
cardinalities \(n_1, n_2, \ldots, n_D\), the number of combinations is:

\[
N = \prod_{j=1}^{D} n_j
\]

At runtime, the consumer is invoked once for each Cartesian combination.
For example, collection instances with 3 paragraphs and 4 annotations produce
12 invocations, each bound to one paragraph occurrence and one annotation
occurrence. In architecture-only analysis, this is a symbolic estimate unless
those cardinalities are supplied by a host.

An empty collection produces zero invocations for that expansion. A
singleton collection produces one invocation.

The product is scoped to the collection instances selected for that
expansion context. Members from unrelated producer invocations are never
combined implicitly.

Repeated requirements for the same artifact kind are subject to Tect's
existing distinct-occurrence matching rule. They must not be estimated as a
naive product with replacement; the current static estimator reports these
cases as unresolved rather than claiming an incorrect count.

## 5. Fan-out, repeated production, and nesting

Each consumer of a collection gets an independent invocation set. Consumers
do not consume or mutate a shared collection membership structure.

A later producer invocation creates a new collection instance and can trigger
a new expansion context. It does not retroactively enlarge an earlier
instance or duplicate already scheduled combinations.

Nested collection-producing functions create new collection instances at
their own invocation boundary. Expansion at a downstream consumer uses the
instances actually supplied to that consumer.

Branch alternatives remain independent. A branch's collection instance and
the invocations derived from it belong to that branch's execution context.

## 6. Scheduling and deduplication

An invocation is identified by its function and its expansion context,
including the exact input occurrence combination. The same combination in
the same context is scheduled at most once. A genuinely new producer
invocation or branch context may create a distinct invocation even when
artifact kinds and values are otherwise indistinguishable.

Invocation states include pending, running, completed, blocked, and failed.
A failed or blocked invocation must not silently invalidate independent
invocations.

Execution budgets apply to invocation creation and processing. If the budget
prevents the engine from enumerating or processing the complete frontier, the
result is incomplete, not complete.

## 7. Complexity model

Static architecture and runtime expansion are measured separately.

Let:

- \(V\) be the number of static function nodes.
- \(E\) be the number of static dependency and control-flow edges.
- \(n_j\) be the cardinality of collection dimension \(j\).
- \(D\) be the number of collection dimensions.
- \(I\) be the number of runtime invocations created.
- \(M\) be the number of input requirements per candidate consumer.
- \(Q\) be the number of candidate consumers indexed by the current output kinds.
- \(P\) be the number of outputs in the current branch.
- \(T\) be the current abstract token-pool size.

Let \(K_{in}\) and \(K_{out}\) be the total number of input and output
contract token slots.

The current implementation has these expected costs:

| Operation | Expected complexity |
| --- | --- |
| Build consumer and collection-source indexes | \(O(K_{in} + K_{out})\) |
| Build static dependency edges | \(O(K_{out} + E)\), after indexing |
| Traverse the static graph representation | \(O(V + E)\) |
| Match one consumer's inputs | \(O(T + M)\), including index construction |
| Discover and probe successors for one output branch | \(O(P + Q(T + M))\) |
| Enumerate concrete Cartesian combinations | \(O(D \cdot \prod_j n_j)\) |
| Calculate a Cartesian combination count | \(O(D)\) |

Successor probing also clones the abstract token pool for each candidate, so
its temporary memory and copy cost are \(O(QT)\) per output branch. These
bounds describe the current analyzer, not a future component runtime. The
metrics report structural sizes and observed abstract analysis work; they do
not claim to measure component execution time.

A manual static-graph scaling benchmark is included in the Rust tests. Run it
with:

```bash
cargo test --package Tect benchmark_static_graph_scaling -- --ignored --nocapture
```

It reports elapsed analysis time alongside node, edge, and transition counts;
it deliberately has no timing threshold so correctness tests remain stable
across machines.

Cartesian enumeration has an output-size lower bound: if every combination
must execute, all \(\prod_j n_j\) combinations must be visited. Each yielded
invocation also carries one binding per dimension, giving \(O(D)\) work per
combination. The Rust planner enumerates lazily and retains only the input
dimensions, current indices, and the next invocation record rather than
allocating the entire product up front.

A finite static graph does not imply a finite total execution bound. Cycles
may produce new collection instances and further invocations. Reports must
therefore distinguish static structural complexity, estimated expansion
cardinality, and observed runtime work.

## 8. Complexity instrumentation

Architecture-analysis reports should expose at least:

- static node and edge counts;
- maximum static node degree;
- input/output contract slots indexed;
- successor candidates probed;
- potential collection-producing contracts;
- supplied collection cardinalities, when available;
- estimated Cartesian combinations, or an explicit unknown value;
- analysis transitions and budget consumption.

A future host-integrated runtime can additionally report materialized
collection instances, combinations enumerated, concrete invocation count,
produced runtime token occurrences, and maximum pending invocation count.
The current analyzer must not present abstract graph transitions as concrete
component invocations.

The Rust invocation-planning module can materialize pending invocation records
when a host supplies concrete collection instances and token occurrence IDs.
It enumerates combinations lazily, assigns fresh invocation IDs, preserves
input positions and parent/collection context, and rejects overlapping or
ambiguous collection bindings. It does not execute components and is not yet
wired into the architecture-only `Flow::simulate` traversal.

Metrics are observational. They must not alter scheduling or execution
semantics. Benchmarks should validate scaling separately from correctness
tests.

## 9. Compatibility

This specification adds no syntax, grammar production, contract annotation,
or new user-visible execution construct. Existing programs retain their
surface form. The implementation makes the existing collection/cardinality
semantics operational and explicit.
