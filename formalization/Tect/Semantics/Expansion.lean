import Tect.Core.Types

namespace Tect.Semantics

open Tect

/-- Identity of a concrete runtime collection instance. -/
abbrev CollectionId := Nat

/-- Identity of one concrete invocation of a function definition. -/
abbrev InvocationId := Nat

/--
A runtime collection instance is scoped to one producer invocation and output
branch. Its members are token occurrence IDs, not artifact declaration IDs.
-/
structure CollectionInstance where
  id : CollectionId
  producerInvocation : InvocationId
  producer : FunctionId
  branchIndex : Nat
  artifact : ArtifactId
  members : List TokenId
  deriving DecidableEq, Repr

/-- State of one concrete function invocation. -/
inductive InvocationStatus where
  | pending
  | running
  | completed
  | blocked
  | failed
  deriving DecidableEq, Repr

/--
One concrete execution of a function definition. The input list records exact
token occurrences; collection context records the instances from which the
Cartesian combination was selected.
-/
structure Invocation where
  id : InvocationId
  function : FunctionId
  inputs : List TokenId
  parent : Option InvocationId := none
  collectionContext : List CollectionId := []
  status : InvocationStatus := .pending
  deriving DecidableEq, Repr

/--
Enumerate index combinations for a Cartesian expansion. Each dimension
contributes an index in its range. An empty dimension yields no combinations.
-/
def cartesianIndices : List Nat → List (List Nat)
  | [] => [[]]
  | size :: rest =>
      (List.range size).flatMap fun index =>
        (cartesianIndices rest).map fun suffix => index :: suffix

/--
Materialize the Cartesian product of collection members. This is a semantic
definition; the Rust architecture analyzer currently reports symbolic sizes
rather than executing these combinations.
-/
def cartesianProduct {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | dimension :: rest =>
      dimension.flatMap fun member =>
        (cartesianProduct rest).map fun suffix => member :: suffix

/-- Build one invocation record for each concrete Cartesian input combination. -/
def buildInvocations (function : FunctionId) (parent : Option InvocationId)
    (contexts : List CollectionId) : Nat → List (List TokenId) → List Invocation
  | _, [] => []
  | nextId, inputs :: rest =>
      { id := nextId
        function := function
        inputs := inputs
        parent := parent
        collectionContext := contexts
        status := .pending } ::
      buildInvocations function parent contexts (nextId + 1) rest

/--
Collection inputs must refer to distinct collection instances and disjoint
token occurrences. This is the formal counterpart of the Rust planner's
distinct-occurrence validation.
-/
def CollectionInstancesWellFormed (collections : List CollectionInstance) : Prop :=
  (collections.map (fun collection => collection.id)).Nodup ∧
  (collections.flatMap (fun collection => collection.members)).Nodup

/--
Create independent pending invocations for all member combinations from
well-formed collection instances.
-/
def invocationsFor (startId : InvocationId) (function : FunctionId)
    (parent : Option InvocationId) (collections : List CollectionInstance)
    (_valid : CollectionInstancesWellFormed collections) : List Invocation :=
  buildInvocations function parent (collections.map (fun collection => collection.id))
    startId (cartesianProduct (collections.map (fun collection => collection.members)))

/-- Number of combinations in a Cartesian expansion. -/
def cartesianExpansionCount : List Nat → Nat
  | [] => 1
  | size :: rest => size * cartesianExpansionCount rest

/--
The number of enumerated Cartesian index combinations equals the product of
the dimension cardinalities.
-/
theorem cartesianIndices_length (sizes : List Nat) :
    (cartesianIndices sizes).length = cartesianExpansionCount sizes := by
  induction sizes with
  | nil => rfl
  | cons size rest inductionHypothesis =>
      simp [cartesianIndices, cartesianExpansionCount, inductionHypothesis]

/-- The materialized Cartesian product has the product of its dimension sizes. -/
theorem cartesianProduct_length {α : Type} (dimensions : List (List α)) :
    (cartesianProduct dimensions).length =
      cartesianExpansionCount (dimensions.map List.length) := by
  induction dimensions with
  | nil => rfl
  | cons dimension rest inductionHypothesis =>
      induction dimension with
      | nil => simp [cartesianProduct, cartesianExpansionCount]
      | cons member tail tailHypothesis =>
          simp [cartesianProduct, cartesianExpansionCount, tailHypothesis, inductionHypothesis]

/-- Invocation construction preserves the number of input combinations. -/
theorem buildInvocations_length
    (function : FunctionId) (parent : Option InvocationId)
    (contexts : List CollectionId) (startId : Nat)
    (combinations : List (List TokenId)) :
    (buildInvocations function parent contexts startId combinations).length =
      combinations.length := by
  induction combinations generalizing startId with
  | nil => rfl
  | cons inputs rest inductionHypothesis =>
      simp [buildInvocations, inductionHypothesis]

/-- Concrete invocation count is the Cartesian product of collection sizes. -/
theorem invocationsFor_length
    (startId : InvocationId) (function : FunctionId)
    (parent : Option InvocationId) (collections : List CollectionInstance)
    (valid : CollectionInstancesWellFormed collections) :
    (invocationsFor startId function parent collections valid).length =
      cartesianExpansionCount (collections.map (fun collection => collection.members.length)) := by
  simp [invocationsFor, buildInvocations_length, cartesianProduct_length]

/-- No dimensions denotes one empty combination. -/
theorem cartesianExpansionCount_no_dimensions :
    cartesianExpansionCount [] = 1 := by
  rfl

/-- Any empty collection dimension eliminates all combinations. -/
theorem cartesianExpansionCount_zero_dimension
    (before after : List Nat) :
    cartesianExpansionCount (before ++ [0] ++ after) = 0 := by
  induction before with
  | nil =>
      simp [cartesianExpansionCount]
  | cons size rest inductionHypothesis =>
      simp [cartesianExpansionCount, inductionHypothesis]

/-- Three paragraph members and four annotation members yield twelve pairs. -/
theorem paragraphs_annotations_cartesian_count :
    cartesianExpansionCount [3, 4] = 12 := by
  decide

end Tect.Semantics
