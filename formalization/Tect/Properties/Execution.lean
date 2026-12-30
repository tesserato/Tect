import Tect.Semantics.Execution

namespace Tect.Properties

open Tect
open Tect.Semantics

/-- Production never removes an occurrence that was already available. -/
theorem produce_preserves_existing_tokens
    (state : State) (expanded : Bool) (outputs : List Token)
    (token : Token) (available : token ∈ state.available) :
    token ∈ (produce state expanded outputs).available := by
  simp [produce, available]

/-- Production allocates one fresh ID for every output occurrence. -/
theorem produce_advances_token_supply
    (state : State) (expanded : Bool) (outputs : List Token) :
    (produce state expanded outputs).nextTokenId =
      state.nextTokenId + outputs.length := by
  simp [produce]

/-- A single output receives the state's next fresh occurrence ID. -/
theorem produce_single_output_gets_fresh_id
    (state : State) (expanded : Bool) (output : Token) :
    (produce state expanded [output]).available =
      state.available ++
        adjustedOutputs expanded [{ output with id := state.nextTokenId }] := by
  simp [produce, freshenOutputs]

/-- Production preserves the record of constants used by earlier steps. -/
theorem produce_preserves_used_constants
    (state : State) (expanded : Bool) (outputs : List Token) :
    (produce state expanded outputs).usedConstants = state.usedConstants := by
  rfl

/-- An unexpanded application preserves its output cardinalities. -/
theorem unexpanded_outputs_keep_cardinality (outputs : List Token) :
    adjustedOutputs false outputs = outputs := by
  simp [adjustedOutputs]

/-- Outputs of this expanded application are represented as collections. -/
theorem expanded_outputs_are_collections (outputs : List Token) :
    adjustedOutputs true outputs =
      outputs.map (fun token => { token with cardinality := Cardinality.collection }) := by
  simp [adjustedOutputs]

/--
Every branch successor retains all occurrences that were present before
production. Each branch has its own output set and continuation target.
-/
theorem branch_successor_preserves_existing_tokens
    (state : State) (expanded : Bool)
    (branches : List OutputBranch) (successor : State × OutputBranch)
    (isSuccessor : successor ∈ branchSuccessors state expanded branches)
    (token : Token) (available : token ∈ state.available) :
    token ∈ successor.1.available := by
  rcases List.mem_map.mp isSuccessor with ⟨branch, _, successorEq⟩
  subst successor
  exact produce_preserves_existing_tokens
    state expanded branch.outputs token available

/-- Branching preserves the used-constant record in every successor pool. -/
theorem branch_successor_preserves_used_constants
    (state : State) (expanded : Bool)
    (branches : List OutputBranch) (successor : State × OutputBranch)
    (isSuccessor : successor ∈ branchSuccessors state expanded branches) :
    successor.1.usedConstants = state.usedConstants := by
  rcases List.mem_map.mp isSuccessor with ⟨branch, _, successorEq⟩
  subst successor
  rfl

/-- A branch successor retains exactly the output branch's control target. -/
theorem branch_successor_preserves_target
    (state : State) (expanded : Bool)
    (branches : List OutputBranch) (successor : State × OutputBranch)
    (isSuccessor : successor ∈ branchSuccessors state expanded branches) :
    ∃ branch, branch ∈ branches ∧ successor.2 = branch := by
  rcases List.mem_map.mp isSuccessor with ⟨branch, branchIn, successorEq⟩
  subst successor
  exact ⟨branch, branchIn, rfl⟩

/--
Matching a constant leaves the entire available pool untouched. This is the
read-only-token rule of Tect.
-/
theorem constant_matching_preserves_pool
    (available : List Token) (actual : Token) :
    consumeMatched ArtifactKind.constant available actual = available := by
  exact consumeMatched_constant available actual

/--
Matching a variable consumes one occurrence using list erasure. If the same
artifact has multiple distinct occurrences, only the matched occurrence is
targeted.
-/
theorem variable_matching_erases_matched_occurrence
    (available : List Token) (actual : Token) :
    consumeMatched ArtifactKind.variable available actual =
      available.erase actual := by
  exact consumeMatched_variable available actual

/-- Error tokens follow the same consumable rule as variable tokens. -/
theorem error_matching_erases_matched_occurrence
    (available : List Token) (actual : Token) :
    consumeMatched ArtifactKind.error available actual =
      available.erase actual := by
  exact consumeMatched_error available actual

/--
For a single required input, successful matching applies exactly the
artifact-kind-specific consumption rule and records a constant as used.
-/
theorem single_input_matching_effect
    (program : Program) (required actual : Token) (available : List Token)
    (kind : ArtifactKind)
    (candidate :
      available.find? (fun token =>
        token.artifact == required.artifact &&
        !([].contains token.id)) = some actual)
    (resolvedKind : artifactKind? program actual.artifact = some kind) :
    matchInputs program [required] available [] =
      some
        ( consumeMatched kind available actual
        , required.cardinality == Cardinality.unitary &&
            actual.cardinality == Cardinality.collection
        , if kind == ArtifactKind.constant then [actual.id] else [] ) := by
  simp only [List.not_mem_nil, List.contains_nil, Bool.not_false, Bool.and_true] at candidate
  simp [matchInputs, candidate, resolvedKind, consumeMatched]

/-- Zero fuel preserves the analysis frontier exactly. -/
theorem zero_fuel_preserves_frontier
    (program : Program) (frontier : List Configuration) :
    runFuel program 0 frontier = frontier := by
  rfl

end Tect.Properties
