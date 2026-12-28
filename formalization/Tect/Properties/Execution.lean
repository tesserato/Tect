import Tect.Semantics.Execution

namespace Tect.Properties

open Tect
open Tect.Semantics

/-- Production never removes a token that was already available. -/
theorem produce_preserves_existing_tokens
    (state : State) (function : FunctionDefinition) (outputs : List Token)
    (token : Token) (available : token ∈ state.available) :
    token ∈ (produce state function outputs).available := by
  simp [produce, available]

/-- Production preserves the expansion metadata. -/
theorem produce_preserves_expansion_metadata
    (state : State) (function : FunctionDefinition) (outputs : List Token) :
    (produce state function outputs).expandedFunctions =
      state.expandedFunctions := by
  rfl

/-- Production allocates one fresh ID for every output occurrence. -/
theorem produce_advances_token_supply
    (state : State) (function : FunctionDefinition) (outputs : List Token) :
    (produce state function outputs).nextTokenId =
      state.nextTokenId + outputs.length := by
  simp [produce]

/-- A single output receives the state's next fresh occurrence ID. -/
theorem produce_single_output_gets_fresh_id
    (state : State) (function : FunctionDefinition) (output : Token) :
    (produce state function [output]).available =
      state.available ++
        adjustedOutputs state function [{ output with id := state.nextTokenId }] := by
  simp [produce, freshenOutputs]

/-- Production preserves the record of constants used by earlier steps. -/
theorem produce_preserves_used_constants
    (state : State) (function : FunctionDefinition) (outputs : List Token) :
    (produce state function outputs).usedConstants = state.usedConstants := by
  rfl

/-- If a function is not expanded, production preserves output cardinalities. -/
theorem unexpanded_outputs_keep_cardinality
    (state : State) (function : FunctionDefinition) (outputs : List Token)
    (notExpanded : function.id ∉ state.expandedFunctions) :
    adjustedOutputs state function outputs = outputs := by
  simp [adjustedOutputs, notExpanded]

/-- Every output of an expanded function is represented as a collection. -/
theorem expanded_outputs_are_collections
    (state : State) (function : FunctionDefinition) (outputs : List Token)
    (expanded : function.id ∈ state.expandedFunctions) :
    adjustedOutputs state function outputs =
      outputs.map (fun token => { token with cardinality := Cardinality.collection }) := by
  simp [adjustedOutputs, expanded]

/--
Every branch successor retains all tokens that were present before
production. Each branch has its own output set and continuation target.
-/
theorem branch_successor_preserves_existing_tokens
    (state : State) (function : FunctionDefinition)
    (branches : List OutputBranch) (successor : State × OutputBranch)
    (isSuccessor : successor ∈ branchSuccessors state function branches)
    (token : Token) (available : token ∈ state.available) :
    token ∈ successor.1.available := by
  rcases List.mem_map.mp isSuccessor with ⟨branch, _, successorEq⟩
  subst successor
  exact produce_preserves_existing_tokens
    state function branch.outputs token available

/-- Branching preserves expansion metadata in every successor pool. -/
theorem branch_successor_preserves_expansion_metadata
    (state : State) (function : FunctionDefinition)
    (branches : List OutputBranch) (successor : State × OutputBranch)
    (isSuccessor : successor ∈ branchSuccessors state function branches) :
    successor.1.expandedFunctions = state.expandedFunctions := by
  rcases List.mem_map.mp isSuccessor with ⟨branch, _, successorEq⟩
  subst successor
  rfl

/-- Branching preserves the used-constant record in every successor pool. -/
theorem branch_successor_preserves_used_constants
    (state : State) (function : FunctionDefinition)
    (branches : List OutputBranch) (successor : State × OutputBranch)
    (isSuccessor : successor ∈ branchSuccessors state function branches) :
    successor.1.usedConstants = state.usedConstants := by
  rcases List.mem_map.mp isSuccessor with ⟨branch, _, successorEq⟩
  subst successor
  rfl

/-- A branch successor retains exactly the output branch's control target. -/
theorem branch_successor_preserves_target
    (state : State) (function : FunctionDefinition)
    (branches : List OutputBranch) (successor : State × OutputBranch)
    (isSuccessor : successor ∈ branchSuccessors state function branches) :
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
  simp [matchInputs, candidate, resolvedKind, consumeMatched]

/-- Zero fuel preserves the analysis frontier exactly. -/
theorem zero_fuel_preserves_frontier
    (program : Program) (frontier : List Configuration) :
    runFuel program 0 frontier = frontier := by
  rfl

end Tect.Properties
