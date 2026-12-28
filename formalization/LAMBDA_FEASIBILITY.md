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

The initial reduction examples cover:

1. Identity: `(λx.x) y → y`.
2. Constant function: `(λx.y) z → y`.
3. Higher-order application:
   `(λf.λx.f x) (λz.z) → λx.(λz.z) x → λx.x`.
4. Capture avoidance: substitution alpha-renames a conflicting binder.
5. Shadowing: substitution stops at a binder for the substituted variable.

These examples validate the basic syntax and substitution path. They are not
yet a proof of confluence, normalization properties, standardization, or
computational universality.

## Findings about existing Tect semantics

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
definitions. In particular, a function definition is a static graph node; it
is not a value that can be produced, stored in a token, passed as an argument,
or returned by another function. The execution semantics also has no
substitution operation over runtime values.

This matters for the higher-order example. Its argument is itself an
abstraction, and its result is another abstraction. A faithful direct encoding
must preserve those function values and their application behavior. Merely
connecting static function nodes with artifact dependencies does not establish
that behavior.

Cycles do not close this gap: they allow graph paths to revisit static
functions, but do not by themselves implement beta reduction, closure capture,
or substitution.

## Feasibility result

The initial feasibility gate is **not passed** for a direct, compositional
encoding of lambda terms into the existing formal Tect runtime.

The gap is specifically the representation and manipulation of function
values. The identity example can be imitated as a simple artifact contract,
but that does not provide a general encoding of abstraction and application.
The higher-order example exposes the missing capability.

This is deliberately a scoped result, not a theorem that no possible compiler
could translate lambda calculus into a finite Tect architecture. Such a
compiler might encode terms indirectly into graph structure or token
multiplicities, but its representation, evaluator, and correctness proof would
need to be constructed. The current semantics does not supply them, and this
study does not assume them.

Consequently, the current evidence does not establish that Tect is
computationally universal. Nor does it establish a general impossibility
result for every encoding. It establishes that the straightforward
function-as-function-node / application-as-data-dependency interpretation is
insufficient without a further, semantics-preserving encoding.

## Next proof obligations

1. Prove general substitution properties: identity, freshness, composition,
   and preservation of free variables.
2. Add alpha-equivalence and prove beta reduction is independent of binder
   naming.
3. Formalize a candidate encoding into existing Tect programs, without
   changing Tect definitions.
4. Demonstrate how a Tect execution state represents an arbitrary lambda term,
   including nested abstractions and function-valued arguments.
5. Prove beta-step simulation and rule out spurious observable behavior.
6. If no such encoding can be defined, formulate a precise impossibility
   theorem for a clearly delimited class of encodings rather than claiming
   unrestricted impossibility.
7. Only after a faithful encoding exists, prove lambda-calculus universality
   and compose it with Tect execution correspondence.

## Acceptance boundary

A successful feasibility result must provide either:

- A concrete encoding and checked Lean theorems showing that beta reduction is
  simulated by existing Tect execution; or
- A formal impossibility theorem whose assumptions precisely characterize the
  allowed encoding class.

Examples and informal analogies alone are insufficient. No Tect language or
execution changes are part of this work.
