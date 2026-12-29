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

The new TectExpressiveness.lean results establish:

- branchSuccessors_preserves_branch_order: every supplied output branch is
  retained in the same order.
- branchSuccessors_count: exactly one successor is created per supplied
  branch.
- branchSuccessors_shape_independent_of_state: branch identities and order
  do not depend on the runtime token pool.
- explicit_continuation_is_direct: next directly supplies a continuation
  target; it is not a state-dependent branch predicate.

Thus, output alternatives are explored as alternatives; the branch layer does
not evaluate a condition and select one branch. Input matching can block a
function when required tokens are absent, but that is not equivalent to
choosing one of several output branches based on a value predicate.

## Indirect encodings: what has and has not been ruled out

These results rule out a tempting encoding strategy: representing a lambda
conditional by declaring several output branches and expecting Tect to select
the correct branch from the current token state. The formal branch semantics
does not do that.

They do not prove that every indirect encoding is impossible. An encoding
might represent terms through token multiplicities, graph topology, or a
multi-step protocol. It would need a representation relation, an evaluator
using only existing transitions, and proofs that each simulated beta step is
correct and that no spurious observable result is introduced.

The absence of first-class closure values is a limitation of direct
representation, not by itself a universal impossibility theorem. An indirect
encoding could represent a closure as a graph plus environment tokens, but
the existing semantics would still need to demonstrate how application
selects and executes the correct body and environment.

## Feasibility result

The direct, compositional encoding of higher-order lambda terms is not
established. The current formal results identify two concrete obstacles:

1. Tect tokens do not carry function values or closure environments.
2. Output branches are alternatives, not predicate-selected outcomes.

The first obstacle prevents treating static function definitions as
first-class lambda abstractions without an additional encoding. The second
prevents treating branch declarations as ordinary conditional evaluation.

No unrestricted impossibility theorem is claimed. A general impossibility
claim would require a formal definition of the allowed encoding class. The
current results instead prove limitations of the direct function-node and
branch-selection interpretations.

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
