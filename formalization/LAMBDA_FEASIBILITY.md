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
- `guarded_continuation_enabled_by_token` and
  `guarded_continuation_disabled_without_token`: after a branch has produced
  an artifact, a downstream function requiring that artifact is a possible
  continuation when the token is present and is not a continuation when it is
  absent.

The last pair is an important qualification. Tect does have state-dependent
control gating through ordinary input matching. It is therefore inaccurate to
say that all control-flow selection is state-independent. What is
state-independent is the list of output branches created by a function.
Continuation eligibility is state-dependent because `canExecute` checks the
destination's complete input contract.

This gating is not yet a complete conditional construct for lambda evaluation.
It establishes a way to enable or disable a downstream function based on token
availability, but not a deterministic, exclusive conditional over arbitrary
runtime values. A complete encoding must account for what happens to every
alternative execution path and prove that exactly the intended computation is
observable.

## Indirect encodings: what has and has not been ruled out

The results rule out a tempting encoding strategy: representing a lambda
conditional by declaring several output branches and expecting Tect to select
one branch based on the current token state. The branch-construction layer
retains every declared output branch.

A more elaborate encoding could use branch alternatives together with
state-dependent downstream input matching. The guarded-continuation theorems
confirm that this mechanism exists. However, because execution explores every
output branch, such an encoding must prove that unintended branches cannot
produce spurious results and that the intended continuation is uniquely
observable. No such proof or general encoding is currently supplied.

Other possible representations might use token multiplicities, graph topology,
or a multi-step protocol. Each would need:

1. A representation relation between arbitrary lambda terms and Tect programs
   plus runtime states.
2. An evaluator expressed entirely through existing Tect transitions.
3. A beta-step simulation theorem.
4. A proof that all Tect paths preserve the representation and do not add
   spurious observable results.
5. A proof that the representation handles nested abstractions and
   function-valued arguments, not only first-order examples.

The absence of first-class closure values is a limitation of direct
representation, not by itself a universal impossibility theorem. An indirect
encoding could represent a closure as a graph plus environment tokens, but the
existing semantics would still need to demonstrate how application selects
and executes the correct body and environment.

## Feasibility result

A faithful encoding of higher-order lambda terms has not been established.
The current formal results identify concrete obstacles:

1. Tect tokens do not carry function values or closure environments.
2. Output branches are all explored rather than predicate-selected at branch
   construction.
3. Downstream function eligibility can depend on token availability, but a
   complete encoding must control all alternative paths and prove that no
   spurious result is observable.

No unrestricted impossibility theorem is claimed. A general impossibility
claim would require a formal definition of the allowed encoding class. The
current results prove limitations of direct function-node and branch-selection
interpretations, while leaving more elaborate encodings open.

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
5. Prove a beta-step simulation theorem using only existing Tect transitions.
6. Prove that the encoding does not introduce spurious observable behavior.
7. If no encoding can be defined, formalize a restricted encoding class and
   prove impossibility for that class.
8. Only after a faithful encoding exists, prove lambda-calculus universality
   and compose it with Tect execution correspondence.

## Acceptance boundary

A successful universality result requires a concrete encoding and checked
Lean theorems showing beta-reduction simulation by existing Tect execution.
A negative result must be an impossibility theorem with assumptions that
precisely characterize its encoding class. Examples and informal analogies
alone are insufficient. No Tect language or execution changes are part of
this work.
