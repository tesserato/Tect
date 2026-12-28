import Tect.Properties.Execution

namespace Tect.Refinement

open Tect
open Tect.Semantics

/--
A normalized view of the Rust analyzer's abstract `TokenPool`.

The Rust implementation stores the three artifact kinds in separate vectors
and stores provenance in `token_to_origin_node`. The formal semantics stores
one ordered occurrence list and does not model graph provenance. This view makes
that representation boundary explicit without claiming that the Rust data
structure is definitionally equal to the Lean state.
-/
structure RustPoolView where
  variables : List Token
  errors : List Token
  constants : List Token
  originTokenIds : List TokenId
  expandedNodes : List FunctionId
  constantsUsed : List TokenId
  /-- Rust's next fresh abstract occurrence identifier. -/
  nextTokenId : TokenId
  deriving Repr

namespace RustPoolView

/-- The available tokens, normalized in the order of the Rust kind-specific pools. -/
def available (pool : RustPoolView) : List Token :=
  pool.variables ++ pool.errors ++ pool.constants

/-- Project the runtime-relevant fields into the language-level state. -/
def toCoreState (pool : RustPoolView) : State :=
  { available := pool.available
    expandedFunctions := pool.expandedNodes
    usedConstants := pool.constantsUsed
    nextTokenId := pool.nextTokenId }

/-- The projection preserves the normalized available-occurrence sequence. -/
theorem toCoreState_available (pool : RustPoolView) :
    pool.toCoreState.available =
      pool.variables ++ pool.errors ++ pool.constants := by
  rfl

/-- The projection preserves expanded-node metadata. -/
theorem toCoreState_expandedNodes (pool : RustPoolView) :
    pool.toCoreState.expandedFunctions = pool.expandedNodes := by
  rfl

/-- The projection preserves the fresh-occurrence supply. -/
theorem toCoreState_nextTokenId (pool : RustPoolView) :
    pool.toCoreState.nextTokenId = pool.nextTokenId := by
  rfl

/-- The projection preserves the constants-used metadata. -/
theorem toCoreState_constantsUsed (pool : RustPoolView) :
    pool.toCoreState.usedConstants = pool.constantsUsed := by
  rfl

/--
Every token represented in a Rust pool has an origin entry.

The Rust analyzer only matches an occurrence when `token_to_origin_node` contains
its UID. This invariant is therefore a precondition for relating a successful
Rust match to the origin-free core semantics.
-/
def OriginsComplete (pool : RustPoolView) : Prop :=
  ∀ token, token ∈ pool.available → token.id ∈ pool.originTokenIds

/-- Token occurrence identifiers are unique in the normalized pool. -/
def UniqueTokenIds (pool : RustPoolView) : Prop :=
  (pool.available.map Token.id).Nodup

/--
A pool invariant suitable for the first refinement lemmas.

Uniqueness is needed because the Rust implementation tracks matched token
values while the core matcher tracks their occurrence identifiers. Origin
completeness is needed because the Rust engine ignores a candidate whose
origin entry is absent.
-/
def RefinementInvariant (pool : RustPoolView) : Prop :=
  pool.OriginsComplete ∧ pool.UniqueTokenIds

end RustPoolView

/--
For a single required input, the abstract transition applies the
kind-specific consumption rule and records a used constant. This is the
current proven single-input bridge point; a multi-input refinement theorem
is intentionally not claimed here.
-/
theorem single_input_core_match_effect
    (program : Program) (required actual : Token) (pool : RustPoolView)
    (kind : ArtifactKind)
    (candidate :
      pool.available.find? (fun token =>
        token.artifact == required.artifact &&
        !([].contains token.id)) = some actual)
    (resolvedKind : artifactKind? program actual.artifact = some kind) :
    matchInputs program [required] pool.available [] =
      some
        ( consumeMatched kind pool.available actual
        , required.cardinality == Cardinality.unitary &&
            actual.cardinality == Cardinality.collection
        , if kind == ArtifactKind.constant then [actual.id] else [] ) := by
  exact single_input_matching_effect
    program required actual pool.available kind candidate resolvedKind

end Tect.Refinement
