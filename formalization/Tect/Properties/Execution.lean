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

/-- Production changes only the available-token pool. -/
theorem produce_preserves_expansion_metadata
    (state : State) (function : FunctionDefinition) (outputs : List Token) :
    (produce state function outputs).expandedFunctions =
      state.expandedFunctions := by
  rfl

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
production. The branch can add tokens, but cannot mutate another branch's
input pool.
-/
theorem branch_successor_preserves_existing_tokens
    (state successor : State) (function : FunctionDefinition)
    (branches : List (List Token))
    (isSuccessor : successor ∈ branchSuccessors state function branches)
    (token : Token) (available : token ∈ state.available) :
    token ∈ successor.available := by
  rcases List.mem_map.mp isSuccessor with ⟨branch, _, successorEq⟩
  subst successor
  exact produce_preserves_existing_tokens state function branch token available

/-- Branching does not alter expansion metadata in any successor. -/
theorem branch_successor_preserves_expansion_metadata
    (state successor : State) (function : FunctionDefinition)
    (branches : List (List Token))
    (isSuccessor : successor ∈ branchSuccessors state function branches) :
    successor.expandedFunctions = state.expandedFunctions := by
  rcases List.mem_map.mp isSuccessor with ⟨branch, _, successorEq⟩
  subst successor
  rfl

/-- Branching does not alter the used-constant record in any successor. -/
theorem branch_successor_preserves_used_constants
    (state successor : State) (function : FunctionDefinition)
    (branches : List (List Token))
    (isSuccessor : successor ∈ branchSuccessors state function branches) :
    successor.usedConstants = state.usedConstants := by
  rcases List.mem_map.mp isSuccessor with ⟨branch, _, successorEq⟩
  subst successor
  rfl

/--
A branch successor's available pool consists precisely of the original pool
followed by the adjusted outputs of that branch.
-/
theorem branch_successor_has_own_outputs
    (state successor : State) (function : FunctionDefinition)
    (branches : List (List Token))
    (isSuccessor : successor ∈ branchSuccessors state function branches) :
    ∃ branch, branch ∈ branches ∧
      successor.available = state.available ++ adjustedOutputs state function branch := by
  rcases List.mem_map.mp isSuccessor with ⟨branch, branchIn, successorEq⟩
  subst successor
  exact ⟨branch, branchIn, rfl⟩

/--
Matching a constant leaves the entire available pool untouched. This is the
read-only-token rule of Tect, independently of the matching algorithm.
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
This connects the abstract consumption operation to the actual matcher.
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

/--
A failed function attempt leaves the pool unchanged.

The evaluator can therefore retain a pool when a particular ordered flow step
cannot run on it.
-/
theorem failed_execution_preserves_pool
    (program : Program) (state : State) (function : FunctionDefinition)
    (failed : executeFunction program state function = none) :
    advance program state function = [state] := by
  simp [advance, failed]

/-- Evaluating an empty flow leaves the supplied active pools unchanged. -/
theorem empty_flow_preserves_states
    (program : Program) (states : List State) :
    run program states [] = states := by
  rfl

end Tect.Properties
