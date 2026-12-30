import Tect.Core.Types

namespace Tect.Semantics

open Tect

/-- Identity of one abstract collection occurrence in an analysis path. -/
abbrev CollectionId := Nat

/-- Identity of one logical application of a function contract. -/
abbrev LogicalInvocationId := Nat

/-- Identity shared by the logical applications in one expansion. -/
abbrev ExpansionGroupId := Nat

/-- A token ID used as an abstract artifact-occurrence identity. -/
abbrev ArtifactOccurrenceId := TokenId

/--
An abstract collection occurrence is scoped to one logical producer
application, output branch, and artifact. Its members are occurrence
identities, not concrete artifact values.
-/
structure CollectionInstance where
  id : CollectionId
  producerInvocation : LogicalInvocationId
  producer : FunctionId
  branchIndex : Nat
  artifact : ArtifactId
  members : List ArtifactOccurrenceId
  deriving DecidableEq, Repr

/-- One collection instance assigned to a unitary contract input. -/
structure CollectionInput where
  inputIndex : Nat
  collection : CollectionInstance
  deriving DecidableEq, Repr

/-- A binding of one function-contract input in a logical application. -/
inductive InputBinding where
  | occurrence (inputIndex : Nat) (occurrence : ArtifactOccurrenceId)
  | collection (inputIndex : Nat) (collection : CollectionId)
  | collectionMember (inputIndex : Nat) (collection : CollectionId)
      (occurrence : ArtifactOccurrenceId)
  deriving DecidableEq, Repr

namespace InputBinding

def inputIndex : InputBinding → Nat
  | .occurrence index _ => index
  | .collection index _ => index
  | .collectionMember index _ _ => index

end InputBinding

/--
One abstract application of a function contract to selected input
occurrences. It has no execution lifecycle.
-/
structure LogicalInvocation where
  id : LogicalInvocationId
  function : FunctionId
  inputs : List InputBinding
  expansionGroup : Option ExpansionGroupId := none
  collectionContext : List CollectionId := []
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
Materialize abstract member combinations for distinct collection instances.
This manipulates occurrence identities only; it does not inspect artifact
values or execute component implementations.
-/
def cartesianProduct {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | dimension :: rest =>
      dimension.flatMap fun member =>
        (cartesianProduct rest).map fun suffix => member :: suffix

/-- Convert one member per collection dimension into input-positioned bindings. -/
def bindCollectionMembers :
    List CollectionInput → List ArtifactOccurrenceId → List InputBinding
  | [], [] => []
  | input :: inputs, occurrence :: occurrences =>
      InputBinding.collectionMember input.inputIndex input.collection.id occurrence ::
        bindCollectionMembers inputs occurrences
  | _, _ => []

/--
Collection dimensions must occupy distinct input positions, refer to distinct
collection instances, and contain disjoint abstract artifact occurrences.
-/
def CollectionInputsWellFormed (inputs : List CollectionInput) : Prop :=
  (inputs.map (fun input => input.inputIndex)).Nodup ∧
  (inputs.map (fun input => input.collection.id)).Nodup ∧
  (inputs.flatMap (fun input => input.collection.members)).Nodup

/--
Build one logical invocation for each valid member combination. Ordinary
bindings are copied by reference into every sibling record.
-/
def buildInvocations (function : FunctionId)
    (ordinaryInputs : List InputBinding)
    (collectionInputs : List CollectionInput)
    (group : Option ExpansionGroupId)
    (contexts : List CollectionId) :
    Nat → List (List ArtifactOccurrenceId) → List LogicalInvocation
  | _, [] => []
  | nextId, members :: rest =>
      { id := nextId
        function := function
        inputs := ordinaryInputs ++ bindCollectionMembers collectionInputs members
        expansionGroup := group
        collectionContext := contexts } ::
      buildInvocations function ordinaryInputs collectionInputs group contexts
        (nextId + 1) rest

/--
Create abstract logical invocations for the Cartesian product of the supplied
collection dimensions. With no dimensions, one ordinary logical invocation
is produced; otherwise the caller supplies the identity of the expansion
group shared by the sibling records.
-/
def invocationsFor (startId : LogicalInvocationId) (function : FunctionId)
    (ordinaryInputs : List InputBinding)
    (collectionInputs : List CollectionInput)
    (group : Option ExpansionGroupId)
    (_valid : CollectionInputsWellFormed collectionInputs) :
    List LogicalInvocation :=
  buildInvocations function ordinaryInputs collectionInputs group
    (collectionInputs.map (fun input => input.collection.id))
    startId (cartesianProduct (collectionInputs.map
      (fun input => input.collection.members)))

/-- Summing a constant over a list multiplies it by the length. -/
theorem sum_map_const {α : Type} (items : List α) (value : Nat) :
    (items.map fun _ => value).sum = items.length * value := by
  induction items with
  | nil => simp
  | cons _ rest hypothesis =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, hypothesis]
      rw [Nat.succ_mul]; omega

/-- Number of combinations in a Cartesian expansion. -/
def cartesianExpansionCount : List Nat → Nat
  | [] => 1
  | size :: rest => size * cartesianExpansionCount rest

/-- The number of enumerated Cartesian index combinations is the product
of the dimension cardinalities. -/
theorem cartesianIndices_length (sizes : List Nat) :
    (cartesianIndices sizes).length = cartesianExpansionCount sizes := by
  induction sizes with
  | nil => rfl
  | cons size rest inductionHypothesis =>
      simp [cartesianIndices, cartesianExpansionCount, inductionHypothesis,
        sum_map_const]

/-- The materialized Cartesian product has the product of its dimension sizes. -/
theorem cartesianProduct_length {α : Type} (dimensions : List (List α)) :
    (cartesianProduct dimensions).length =
      cartesianExpansionCount (dimensions.map List.length) := by
  induction dimensions with
  | nil => rfl
  | cons dimension rest inductionHypothesis =>
      simp [cartesianProduct, cartesianExpansionCount, inductionHypothesis,
        sum_map_const]

/-- Building logical records preserves the number of supplied combinations. -/
theorem buildInvocations_length
    (function : FunctionId)
    (ordinaryInputs : List InputBinding)
    (collectionInputs : List CollectionInput)
    (group : Option ExpansionGroupId)
    (contexts : List CollectionId)
    (startId : Nat)
    (combinations : List (List ArtifactOccurrenceId)) :
    (buildInvocations function ordinaryInputs collectionInputs group contexts
      startId combinations).length = combinations.length := by
  induction combinations generalizing startId with
  | nil => rfl
  | cons members rest inductionHypothesis =>
      simp [buildInvocations, inductionHypothesis]

/-- Logical invocation count equals the product of collection member counts. -/
theorem invocationsFor_length
    (startId : LogicalInvocationId) (function : FunctionId)
    (ordinaryInputs : List InputBinding)
    (collectionInputs : List CollectionInput)
    (group : Option ExpansionGroupId)
    (valid : CollectionInputsWellFormed collectionInputs) :
    (invocationsFor startId function ordinaryInputs collectionInputs group valid).length =
      cartesianExpansionCount
        (collectionInputs.map (fun input => input.collection.members.length)) := by
  simp [invocationsFor, buildInvocations_length, cartesianProduct_length,
    Function.comp_def]

/-- No dimensions denotes one ordinary logical application. -/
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
      simp only [List.cons_append, cartesianExpansionCount] at inductionHypothesis ⊢
      rw [inductionHypothesis, Nat.mul_zero]

/-- Three paragraph members and four annotation members yield twelve pairs. -/
theorem paragraphs_annotations_cartesian_count :
    cartesianExpansionCount [3, 4] = 12 := by
  decide

end Tect.Semantics
