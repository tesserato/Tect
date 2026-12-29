import LambdaCalculus.CountControlBisimulation

namespace Tect.Universality

open Tect
open Tect.Semantics

/-- A runtime pool viewed only as a natural-number count for each artifact. -/
abbrev ArtifactSupplyVector := ArtifactId → Nat

/-- Forget token identity, ordering, and cardinality, retaining artifact counts. -/
def poolArtifactSupply (available : List Token) : ArtifactSupplyVector :=
  fun artifact => artifactSupply artifact available

/-- Positive-contract eligibility in the artifact-count abstraction. -/
def countCanExecute (program : Program) (supply : ArtifactSupplyVector)
    (function : FunctionDefinition) : Bool :=
  countBasedArtifactMatch program function.consumes supply

/-- Count vector remaining after a function's matched inputs are consumed. -/
def countAfterFunctionInputs (program : Program)
    (function : FunctionDefinition) (supply : ArtifactSupplyVector) :
    ArtifactSupplyVector :=
  fun artifact =>
    supply artifact -
      artifactConsumableDemand program function.consumes artifact

/-- Add one fixed output branch's artifact occurrences to a count vector. -/
def countAfterBranchOutputs (supply : ArtifactSupplyVector)
    (outputs : List Token) : ArtifactSupplyVector :=
  fun artifact => supply artifact + artifactSupply artifact outputs

/-- The output alternatives of a function, including Tect's implicit terminal branch. -/
def functionOutputBranches (function : FunctionDefinition) : List OutputBranch :=
  if function.produces.isEmpty then
    [{ outputs := [], next := none }]
  else
    function.produces

/--
The count-only counterpart of executeFunction. It has the same success
condition and output-branch order. Each successor count is obtained by
subtracting consumable variable/error inputs and adding that branch's fixed
outputs. Constants are read without decrementing their supply.
-/
def countExecuteFunction (program : Program) (supply : ArtifactSupplyVector)
    (function : FunctionDefinition) :
    Option (List (ArtifactSupplyVector × OutputBranch)) :=
  if countCanExecute program supply function then
    some ((functionOutputBranches function).map fun branch =>
      (countAfterBranchOutputs
        (countAfterFunctionInputs program function supply)
        branch.outputs, branch))
  else
    none

/--
The count-only counterpart of continuation selection. Explicit next
targets are preserved; otherwise, a destination is enabled by the same
positive artifact-count contract used by the concrete matcher.
-/
def countContinueFromBranch (program : Program)
    (supply : ArtifactSupplyVector) (branch : OutputBranch) :
    List ControlState :=
  match branch.next with
  | some target => [.ready target]
  | none =>
      let destinations := program.functions.filter (fun candidate =>
        hasDataDependency branch candidate &&
          countCanExecute program supply candidate)
      if destinations.isEmpty then
        [.completed]
      else
        destinations.map (fun candidate => .ready candidate.id)

/-- A pointwise-equal pair of predicates filters a list identically. -/
private theorem filter_eq_of_pointwise
    {α : Type} (values : List α)
    (leftPredicate rightPredicate : α → Bool)
    (predicatesAgree : ∀ value,
      leftPredicate value = rightPredicate value) :
    values.filter leftPredicate = values.filter rightPredicate := by
  induction values with
  | nil =>
      rfl
  | cons head rest inductionHypothesis =>
      simp [predicatesAgree head, inductionHypothesis]

/--
For valid runtime pools, concrete eligibility equals the count-only matcher.
Unique occurrence IDs are needed because the concrete matcher uses occurrence
identity to prevent a single physical token from satisfying repeated inputs.
-/
theorem canExecute_eq_countCanExecute
    (program : Program) (state : State)
    (function : FunctionDefinition)
    (idsUnique : RuntimeOccurrenceIdsUnique state.available) :
    canExecute program state function =
      countCanExecute program (poolArtifactSupply state.available) function := by
  have concreteCapacity :=
    canExecute_iff_artifact_count_capacity program state function idsUnique
  have abstractCapacity :=
    countBasedArtifactMatch_iff_count_capacity
      program function.consumes (poolArtifactSupply state.available)
  have sameSuccess :
      (canExecute program state function = true) ↔
        (countCanExecute program
          (poolArtifactSupply state.available) function = true) :=
    concreteCapacity.trans abstractCapacity.symm
  cases concreteResult : canExecute program state function <;>
    cases abstractResult :
      countCanExecute program (poolArtifactSupply state.available) function <;>
    simp_all

/--
Concrete continuation control is exactly the count-only continuation
function applied to the current token pool's artifact supply vector.
-/
theorem continueFromBranch_eq_count_model
    (program : Program) (state : State) (branch : OutputBranch)
    (invariant : RuntimeIdentityInvariant state) :
    (continueFromBranch program state branch).map
        Configuration.control =
      countContinueFromBranch program
        (poolArtifactSupply state.available) branch := by
  cases next : branch.next with
  | some target =>
      simp [continueFromBranch, countContinueFromBranch, next]
  | none =>
      let concretePredicate := fun candidate : FunctionDefinition =>
        hasDataDependency branch candidate &&
          canExecute program state candidate
      let abstractPredicate := fun candidate : FunctionDefinition =>
        hasDataDependency branch candidate &&
          countCanExecute program
            (poolArtifactSupply state.available) candidate
      have predicatesAgree : ∀ candidate,
          concretePredicate candidate = abstractPredicate candidate := by
        intro candidate
        simp only [concretePredicate, abstractPredicate]
        rw [canExecute_eq_countCanExecute
          program state candidate invariant.1]
      have destinationsEqual :
          program.functions.filter concretePredicate =
            program.functions.filter abstractPredicate :=
        filter_eq_of_pointwise program.functions
          concretePredicate abstractPredicate predicatesAgree
      simp [continueFromBranch, countContinueFromBranch, next,
        concretePredicate, abstractPredicate, destinationsEqual]

/-- Count-vector execution succeeds exactly when concrete execution succeeds. -/
theorem executeFunction_isSome_eq_count_model
    (program : Program) (state : State)
    (function : FunctionDefinition)
    (invariant : RuntimeIdentityInvariant state) :
    (executeFunction program state function).isSome =
      (countExecuteFunction program
        (poolArtifactSupply state.available) function).isSome := by
  rw [executeFunction_isSome_eq_canExecute]
  rw [canExecute_eq_countCanExecute
    program state function invariant.1]
  simp [countExecuteFunction]

private theorem forall₂_map_same
    {α β : Type} (values : List α)
    (leftMap rightMap : α → β) (relation : β → β → Prop)
    (related : ∀ value, relation (leftMap value) (rightMap value)) :
    List.Forall₂ relation (values.map leftMap) (values.map rightMap) := by
  induction values with
  | nil =>
      simp
  | cons head tail inductionHypothesis =>
      simp only [List.map_cons]
      exact List.Forall₂.cons
        (related head) (inductionHypothesis related)

/--
Every successful concrete function execution has a count-model execution
with the same ordered output branches. Its count vectors exactly match the
concrete successor pools, and every concrete successor retains the runtime
identity invariant.
-/
theorem executeFunction_refines_count_model
    (program : Program) (state : State)
    (function : FunctionDefinition)
    (invariant : RuntimeIdentityInvariant state)
    (successors : List (State × OutputBranch))
    (execution :
      executeFunction program state function = some successors) :
    ∃ countSuccessors,
      countExecuteFunction program
        (poolArtifactSupply state.available) function =
          some countSuccessors ∧
      List.Forall₂
        (fun actual abstract =>
          actual.2 = abstract.2 ∧
            (∀ artifact,
              artifactSupply artifact actual.1.available =
                abstract.1 artifact) ∧
            RuntimeIdentityInvariant actual.1)
        successors countSuccessors := by
  unfold executeFunction at execution
  cases matched :
      matchInputs program function.consumes state.available [] with
  | none =>
      simp [matched] at execution
  | some matchedResult =>
      rcases matchedResult with ⟨remaining, expanded, constants⟩
      have matchedInvariant :=
        matchInputs_preserves_pool_identity_invariant
          program function.consumes state.available [] state.nextTokenId
          invariant.1 invariant.2 expanded constants remaining matched
      let nextState : State :=
        { available := remaining
          usedConstants := constants ++ state.usedConstants
          nextTokenId := state.nextTokenId }
      have nextInvariant : RuntimeIdentityInvariant nextState :=
        ⟨matchedInvariant.1, matchedInvariant.2⟩
      let branches := functionOutputBranches function
      let countSuccessors :=
        branches.map (fun branch =>
          (countAfterBranchOutputs
            (countAfterFunctionInputs program function
              (poolArtifactSupply state.available))
            branch.outputs, branch))
      have branchesEquality :
          branchSuccessors nextState expanded branches = successors := by
        simpa [nextState, branches, functionOutputBranches] using execution
      have concreteEligible :
          canExecute program state function = true := by
        simp [canExecute, matched]
      have abstractEligible :
          countCanExecute program
            (poolArtifactSupply state.available) function = true := by
        rw [← canExecute_eq_countCanExecute
          program state function invariant.1]
        exact concreteEligible
      refine ⟨countSuccessors, ?_, ?_⟩
      · simp [countExecuteFunction, abstractEligible,
          countSuccessors, branches]
      · rw [← branchesEquality]
        apply forall₂_map_same branches
          (fun branch =>
            (produce nextState expanded branch.outputs, branch))
          (fun branch =>
            (countAfterBranchOutputs
              (countAfterFunctionInputs program function
                (poolArtifactSupply state.available))
              branch.outputs, branch))
          (fun actual abstract =>
            actual.2 = abstract.2 ∧
              (∀ artifact,
                artifactSupply artifact actual.1.available =
                  abstract.1 artifact) ∧
              RuntimeIdentityInvariant actual.1)
        intro branch
        refine ⟨rfl, ?_, ?_⟩
        · intro artifact
          rw [artifactSupply_produce]
          have residualSupply :=
            matchInputs_residual_artifact_supply program
              function.consumes state.available []
              (remaining, expanded, constants) matched artifact
          simpa [nextState, countAfterBranchOutputs,
            countAfterFunctionInputs, poolArtifactSupply,
            residualSupply]
        · exact produce_preserves_runtime_identity_invariant
            nextState expanded branch.outputs nextInvariant

end Tect.Universality
