import LambdaCalculus.CountExecutionSimulation

namespace Tect.Universality

/-- Component-wise ordering of two artifact-count vectors. -/
def ArtifactSupplyLE
    (lower upper : ArtifactSupplyVector) : Prop :=
  ∀ artifact, lower artifact ≤ upper artifact

/-- A fixed input/output vector transition over artifact counts. -/
structure ArtifactCountTransition where
  input : ArtifactSupplyVector
  output : ArtifactSupplyVector

/-- A count transition is enabled when every input multiplicity is available. -/
def ArtifactCountTransition.Enabled
    (transition : ArtifactCountTransition)
    (supply : ArtifactSupplyVector) : Prop :=
  ∀ artifact, transition.input artifact ≤ supply artifact

/-- Fire a count transition by consuming its input vector and adding its output vector. -/
def ArtifactCountTransition.fire
    (transition : ArtifactCountTransition)
    (supply : ArtifactSupplyVector) : ArtifactSupplyVector :=
  fun artifact =>
    supply artifact - transition.input artifact + transition.output artifact

/--
A function's constant inputs are read without being consumed. They therefore
appear both as required input weight and as returned output weight.
-/
def artifactReadDemand (program : Program) (requirements : List Token)
    (artifact : ArtifactId) : Nat :=
  match artifactKind? program artifact with
  | some .constant => artifactDemand artifact requirements
  | _ => 0

/--
Every required occurrence is either consumable (variable/error/undeclared)
or a read-only constant occurrence. The two demand counts sum to the full
input demand.
-/
theorem artifactDemand_eq_consumable_add_read
    (program : Program) (requirements : List Token)
    (artifact : ArtifactId) :
    artifactConsumableDemand program requirements artifact +
      artifactReadDemand program requirements artifact =
        artifactDemand artifact requirements := by
  cases kind : artifactKind? program artifact with
  | none =>
      simp [artifactConsumableDemand, artifactReadDemand, kind]
  | some kind =>
      cases kind <;>
        simp [artifactConsumableDemand, artifactReadDemand, kind]

/--
The fixed count transition corresponding to one function output branch.
Its input vector is the function contract. Its output vector returns the
constant inputs and adds the branch's declared outputs.
-/
def functionBranchCountTransition
    (program : Program) (function : FunctionDefinition)
    (branch : OutputBranch) : ArtifactCountTransition :=
  { input := fun artifact =>
      artifactDemand artifact function.consumes
    output := fun artifact =>
      artifactReadDemand program function.consumes artifact +
        artifactSupply artifact branch.outputs }

/--
When a function contract is enabled, the count update used by the execution
model is exactly the firing equation of its fixed input/output transition.
-/
theorem count_update_eq_function_transition_fire
    (program : Program) (function : FunctionDefinition)
    (branch : OutputBranch) (supply : ArtifactSupplyVector)
    (enabled :
      (functionBranchCountTransition program function branch).Enabled
        supply) :
    countAfterBranchOutputs
        (countAfterFunctionInputs program function supply)
        branch.outputs =
      (functionBranchCountTransition program function branch).fire supply := by
  funext artifact
  have demandDecomposition :=
    artifactDemand_eq_consumable_add_read
      program function.consumes artifact
  have artifactEnabled := enabled artifact
  simp [countAfterBranchOutputs, countAfterFunctionInputs,
    functionBranchCountTransition, ArtifactCountTransition.fire]
  omega

/-- The eligibility predicate is monotone under component-wise supply growth. -/
theorem countCanExecute_monotone
    (program : Program) (function : FunctionDefinition)
    (lower upper : ArtifactSupplyVector)
    (supplyOrder : ArtifactSupplyLE lower upper)
    (enabled : countCanExecute program lower function = true) :
    countCanExecute program upper function = true := by
  have lowerCapacity :=
    (countBasedArtifactMatch_iff_count_capacity
      program function.consumes lower).mp enabled
  apply (countBasedArtifactMatch_iff_count_capacity
    program function.consumes upper).mpr
  refine ⟨?_, lowerCapacity.2⟩
  intro artifact
  exact Nat.le_trans (lowerCapacity.1 artifact) (supplyOrder artifact)

/-- Firing a fixed count transition is monotone in its initial supply. -/
theorem ArtifactCountTransition.fire_monotone
    (transition : ArtifactCountTransition)
    (lower upper : ArtifactSupplyVector)
    (supplyOrder : ArtifactSupplyLE lower upper) :
    ArtifactSupplyLE (transition.fire lower) (transition.fire upper) := by
  intro artifact
  simp [ArtifactCountTransition.fire]
  omega

/--
No monotone predicate on artifact-count vectors can be an exact zero-test.
The zero marking enables the predicate, but adding one occurrence must
preserve eligibility by monotonicity.
-/
theorem no_monotone_predicate_is_exact_zero_test
    (predicate : ArtifactSupplyVector → Bool)
    (monotone : ∀ lower upper,
      ArtifactSupplyLE lower upper →
      predicate lower = true →
      predicate upper = true)
    (artifact : ArtifactId) :
    ¬ (∀ supply,
      predicate supply = decide (supply artifact = 0)) := by
  intro exactZeroTest
  let zeroSupply : ArtifactSupplyVector := fun _ => 0
  let positiveSupply : ArtifactSupplyVector :=
    fun candidate => if candidate = artifact then 1 else 0
  have supplyOrder : ArtifactSupplyLE zeroSupply positiveSupply := by
    intro candidate
    by_cases sameArtifact : candidate = artifact <;>
      simp [zeroSupply, positiveSupply, sameArtifact]
  have enabledAtZero : predicate zeroSupply = true := by
    rw [exactZeroTest]
    simp [zeroSupply]
  have enabledAtOne :=
    monotone zeroSupply positiveSupply supplyOrder enabledAtZero
  have disabledAtOne : predicate positiveSupply = false := by
    rw [exactZeroTest]
    simp [positiveSupply]
  rw [disabledAtOne] at enabledAtOne
  cases enabledAtOne

/--
An existing function's positive input eligibility cannot be the exact
predicate that an artifact's supply is zero. This is a direct eligibility
limitation; it does not rule out every indirect encoding of computation.
-/
theorem countCanExecute_not_exact_zero_test
    (program : Program) (function : FunctionDefinition)
    (artifact : ArtifactId) :
    ¬ (∀ supply,
      countCanExecute program supply function =
        decide (supply artifact = 0)) := by
  exact no_monotone_predicate_is_exact_zero_test
    (fun supply => countCanExecute program supply function)
    (by
      intro lower upper supplyOrder enabled
      exact countCanExecute_monotone
        program function lower upper supplyOrder enabled)
    artifact

/--
Adding available artifact occurrences cannot disable an already-enabled
inferred continuation. The theorem concerns ready destinations; the special
completed marker is used only when there are no eligible destinations.
-/
theorem countContinue_ready_member_monotone
    (program : Program) (branch : OutputBranch)
    (lower upper : ArtifactSupplyVector)
    (supplyOrder : ArtifactSupplyLE lower upper)
    (functionId : FunctionId)
    (enabled :
      ControlState.ready functionId ∈
        countContinueFromBranch program lower branch) :
    ControlState.ready functionId ∈
      countContinueFromBranch program upper branch := by
  cases next : branch.next with
  | some target =>
      simp [countContinueFromBranch, next] at enabled ⊢
  | none =>
      let lowerDestinations := program.functions.filter (fun candidate =>
        hasDataDependency branch candidate &&
          countCanExecute program lower candidate)
      let upperDestinations := program.functions.filter (fun candidate =>
        hasDataDependency branch candidate &&
          countCanExecute program upper candidate)
      by_cases lowerEmpty : lowerDestinations = []
      · simp [countContinueFromBranch, next, lowerDestinations,
          lowerEmpty] at enabled
      · have mappedMember :
            ControlState.ready functionId ∈
              lowerDestinations.map (fun candidate =>
                ControlState.ready candidate.id) := by
          simpa [countContinueFromBranch, next, lowerDestinations,
            lowerEmpty] using enabled
        rcases List.mem_map.mp mappedMember with
          ⟨candidate, candidateMember, candidateControlEqual⟩
        have candidateFiltered :=
          List.mem_filter.mp candidateMember
        have candidatePredicates :=
          Bool.and_eq_true.mp candidateFiltered.2
        have candidateEnabledUpper :=
          countCanExecute_monotone program candidate lower upper
            supplyOrder candidatePredicates.2
        have candidateUpperMember :
            candidate ∈ upperDestinations := by
          apply List.mem_filter.mpr
          refine ⟨candidateFiltered.1, ?_⟩
          simp [upperDestinations, candidatePredicates.1,
            candidateEnabledUpper]
        have upperNonempty : upperDestinations ≠ [] :=
          List.ne_nil_of_mem candidateUpperMember
        have upperMappedMember :
            ControlState.ready functionId ∈
              upperDestinations.map (fun candidate =>
                ControlState.ready candidate.id) := by
          apply List.mem_map.mpr
          exact ⟨candidate, candidateUpperMember, candidateControlEqual⟩
        simpa [countContinueFromBranch, next, upperDestinations,
          upperNonempty] using upperMappedMember

/--
A function's positive input contract is enabled exactly when its fixed
pre-vector is covered and every required artifact is declared. The chosen
output branch does not affect enabling.
-/
theorem countCanExecute_iff_transition_enabled
    (program : Program) (function : FunctionDefinition)
    (branch : OutputBranch) (supply : ArtifactSupplyVector) :
    countCanExecute program supply function = true ↔
      (functionBranchCountTransition program function branch).Enabled
        supply ∧
      AllRequirementsDeclared program function.consumes := by
  change countBasedArtifactMatch program function.consumes supply = true ↔
    ArtifactDemandCovered function.consumes supply ∧
      AllRequirementsDeclared program function.consumes
  exact countBasedArtifactMatch_iff_count_capacity
    program function.consumes supply

/--
With no explicit branch target, the completed fallback is selected exactly
when no statically data-dependent function has an enabled positive input
contract. This is a terminal no-successor observation, not a continuation
that can execute a zero branch.
-/
theorem countContinue_completed_iff_no_eligible_destination
    (program : Program) (supply : ArtifactSupplyVector)
    (branch : OutputBranch) (noExplicitTarget : branch.next = none) :
    ControlState.completed ∈
        countContinueFromBranch program supply branch ↔
      (program.functions.filter (fun candidate =>
        hasDataDependency branch candidate &&
          countCanExecute program supply candidate)).isEmpty := by
  simp [countContinueFromBranch, noExplicitTarget]

/-- A completed count configuration is terminal and remains unchanged. -/
theorem countStepConfiguration_completed_stable
    (program : Program) (supply : ArtifactSupplyVector) :
    countStepConfiguration program
      { control := .completed, supply := supply } =
        [{ control := .completed, supply := supply }] := by
  rfl

/-- One statically declared function/branch vector transition. -/
structure ProgramCountTransition where
  source : FunctionId
  branch : OutputBranch
  transition : ArtifactCountTransition

/-- All input/output count transitions in a program, generated statically. -/
def functionCountTransitionEntries
    (program : Program) (function : FunctionDefinition) :
    List ProgramCountTransition :=
  (functionOutputBranches function).map (fun branch =>
    { source := function.id
      branch := branch
      transition := functionBranchCountTransition program function branch })

def programCountTransitionCatalog (program : Program) :
    List ProgramCountTransition :=
  program.functions.flatMap
    (functionCountTransitionEntries program)

/--
Every declared function/branch pair contributes its fixed transition to the
program's finite static transition catalogue.
-/
theorem functionBranch_transition_mem_catalog
    (program : Program) (function : FunctionDefinition)
    (functionMember : function ∈ program.functions)
    (branch : OutputBranch)
    (branchMember : branch ∈ functionOutputBranches function) :
    { source := function.id
      branch := branch
      transition := functionBranchCountTransition program function branch :
        ProgramCountTransition } ∈ programCountTransitionCatalog program := by
  unfold programCountTransitionCatalog functionCountTransitionEntries
  apply List.mem_flatMap.mpr
  refine ⟨function, functionMember, ?_⟩
  apply List.mem_map.mpr
  exact ⟨branch, branchMember, rfl⟩

end Tect.Universality
