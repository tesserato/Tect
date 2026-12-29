# Lambda-calculus feasibility study

## Scope

This study evaluates whether the existing Tect language and execution model can
faithfully represent untyped lambda calculus. It does not change Tect syntax,
the Rust engine, or the formal Tect semantics.

The starting point is the graph-execution model at
`architecture/graph-execution-universality`. All conclusions below are about
that model, not about a hypothetical extension.

## Formal lambda calculus

`Tect/Universality/LambdaCalculus.lean` defines:

- Untyped lambda terms: variables, abstractions, and applications.
- Free-variable and all-name collection.
- Capture-avoiding substitution, including alpha-renaming when a binder would
  capture a free variable in the replacement.
- Full compatible beta reduction, including reduction under abstractions and
  in either side of an application.

The checked examples cover identity, constant functions, higher-order
application, capture avoidance, and shadowing. They validate basic syntax and
substitution behavior; they are not a proof of confluence, normalization,
standardization, or computational universality.

## What the current Tect semantics can establish

The current formal core represents:

- A program as finite lists of artifact declarations, groups, and function
  definitions, plus one entry point.
- A function as a static identity, input-token contract, and alternative
  output branches.
- A token using only an occurrence identifier, artifact identifier, and
  unitary/collection cardinality.
- Runtime state using an available-token pool, expansion metadata, consumed
  constant identifiers, and a fresh-token counter.
- Execution as graph transitions over those static definitions and token
  pools.

There is no first-class closure or function-valued runtime object in these
definitions. A function definition is a static graph node; it is not a value
that can be produced, stored in a token, passed as an argument, or returned
by another function. The execution semantics also has no substitution
operation over runtime values.

The formal results establish:

- `branchSuccessors_preserves_branch_order`: every supplied output branch is
  retained in the same order.
- `branchSuccessors_count`: exactly one successor is created per supplied
  branch.
- `branchSuccessors_shape_independent_of_state`: branch identities and order
  do not depend on the runtime token pool.
- `explicit_continuation_is_direct`: `next` directly supplies a continuation
  target.
- `true_guard_selects_left_continuation`,
  `false_guard_rejects_left_continuation`,
  `false_guard_selects_right_continuation`, and
  `true_guard_rejects_right_continuation`: a branch-specific route artifact
  combined with a dual-rail guard token can enable one downstream function
  while making the other ineligible.

The last results qualify the earlier branch-selection limitation. Tect does
not choose which output branches a function creates: every declared output
branch is retained and explored. However, after each branch has produced its
own route artifact, inferred continuation eligibility is state-dependent.
Because a destination must match its complete input contract, the presence of
one guard token can enable a continuation while the absence of its complement
prevents another continuation. A dual-rail representation (exactly one of
true/false guard tokens) can therefore implement a restricted conditional
dispatch using existing transitions.

This is more expressive than a purely state-independent branch model, and it
means that conditional dispatch cannot be ruled out merely because every
output branch is explored. The four theorems establish the local gating
mechanism, not a full evaluator. They do not prove that the inactive branch
cannot leave an observable completed path, nor do they define which completed
paths count as successful results. Those questions must be resolved by any
candidate encoding's observation relation.

## Indirect encodings: what has and has not been ruled out

The direct interpretation of output alternatives as predicate-selected
branches is invalid: branch construction does not inspect the runtime state.
But a more elaborate encoding can combine branch-specific output artifacts
with state-dependent downstream input matching. The dual-rail example proves
that this can dispatch to one of two continuations, under the invariant that
exactly one guard token is present.

That example does not establish a complete conditional operator for arbitrary
lambda terms. A faithful encoding must define and prove at least:

1. How the guard tokens are created and how the exactly-one invariant is
   preserved by every transition.
2. How inactive branch paths are treated, and why they cannot introduce
   spurious observable results.
3. How arbitrary lambda terms, including nested abstractions and
   function-valued arguments, are represented.
4. How application and capture-avoiding substitution are simulated by
   existing Tect transitions.
5. How every simulated beta step corresponds to Tect execution, and how
   Tect execution cannot produce an observable result unrelated to the source
   term.

Other possible representations might use token multiplicities, graph topology,
or a multi-step protocol. Each needs an explicit representation relation, an
evaluator expressed entirely through existing transitions, and a simulation
proof. No complete encoding of that kind is currently supplied.

The absence of first-class closure values is a limitation of direct
representation, not by itself a universal impossibility theorem. An indirect
encoding could represent a closure as a graph plus environment tokens, but
the existing semantics would still need to demonstrate how application
selects and executes the correct body and environment.

## Feasibility result

A faithful encoding of higher-order lambda terms has not been established.
The current formal results identify concrete obstacles and one useful
mechanism:

1. Tect tokens do not carry function values or closure environments.
2. Output branches are all explored rather than selected at branch
   construction.
3. State-dependent continuation eligibility can implement restricted
   conditional dispatch using route and guard tokens.
4. A complete evaluator still needs a representation invariant, a policy for
   inactive paths, and a beta-step simulation theorem.

No unrestricted impossibility theorem is claimed. A general impossibility
claim would require a formal definition of the allowed encoding class. The
current results establish a conditional-dispatch mechanism, but neither a
complete lambda encoding nor an impossibility result.

Consequently, the current evidence does not establish that Tect is
computationally universal. It also does not establish that no possible
indirect encoding exists.

## Remaining proof obligations

1. Prove general substitution properties: identity, freshness, composition,
   and preservation of free variables.
2. Add alpha-equivalence and prove beta reduction is independent of binder
   naming.
3. Define an explicit candidate representation of arbitrary lambda terms
   using only existing Tect program and token structures.
4. Define how a Tect execution state represents an arbitrary term, including
   nested abstractions and function-valued arguments.
5. Formalize a guard-token invariant and prove it is preserved by the
   proposed evaluator.
6. Define observable results and prove inactive branches cannot introduce
   spurious results.
7. Prove a beta-step simulation theorem using only existing Tect transitions.
8. Only after a faithful encoding exists, prove lambda-calculus universality
   and compose it with Tect execution correspondence.

## Acceptance boundary

A successful universality result requires a concrete encoding and checked
Lean theorems showing beta-reduction simulation by existing Tect execution.
A negative result must be an impossibility theorem with assumptions that
precisely characterize its encoding class. Examples and informal analogies
alone are insufficient. No Tect language or execution changes are part of
this work.
