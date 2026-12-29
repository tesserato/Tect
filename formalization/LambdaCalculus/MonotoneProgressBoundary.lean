import LambdaCalculus.PetriTransitionBoundary
import LambdaCalculus.CountExecutionSimulation

namespace Tect.Universality

open Tect
open Tect.Semantics

/--
A nonterminal count-model step. A fixed function/branch transition fires,
then a ready continuation is selected. Terminal completed/blocked outcomes
are deliberately excluded from this relation.
-/
def CountReadyProgress
    (program : Program) (source target : CountConfiguration) : Prop :=
  ∃ (function : FunctionDefinition) (branch : OutputBranch)
    (nextId : FunctionId),
      source.control = .ready function.id ∧
      branch ∈ functionOutputBranches function ∧
      countCanExecute program source.supply function = true ∧
      target.supply =
        (functionBranchCountTransition program function branch).fire
          source.supply ∧
      target.control = .ready nextId ∧
      ControlState.ready nextId ∈
        countContinueFromBranch program target.supply branch

/--
Executable ready-to-ready progress is monotone in artifact supply.
If a function/branch transition can take a smaller count configuration to
a ready continuation, the same function/branch and next control location
can be used from any larger count configuration. The resulting marking
retains the component-wise difference.
-/
theorem countReadyProgress_monotone
    (program : Program) (lower upper target : CountConfiguration)
    (sameControl : upper.control = lower.control)
    (supplyOrder : ArtifactSupplyLE lower.supply upper.supply)
    (progress : CountReadyProgress program lower target) :
    ∃ upperTarget,
      CountReadyProgress program upper upperTarget ∧
      upperTarget.control = target.control ∧
      ArtifactSupplyLE target.supply upperTarget.supply := by
  rcases progress with
    ⟨function, branch, nextId, sourceReady, branchMember,
      lowerEnabled, targetSupply, targetControl, lowerContinuation⟩
  have upperReady : upper.control = .ready function.id := by
    rw [sameControl]
    exact sourceReady
  have upperEnabled :=
    countCanExecute_monotone program function
      lower.supply upper.supply supplyOrder lowerEnabled
  let transition :=
    functionBranchCountTransition program function branch
  let lowerPost := transition.fire lower.supply
  let upperPost := transition.fire upper.supply
  have postOrder :
      ArtifactSupplyLE lowerPost upperPost :=
    ArtifactCountTransition.fire_monotone
      transition lower.supply upper.supply supplyOrder
  have lowerContinuationNormalized :
      ControlState.ready nextId ∈
        countContinueFromBranch program lowerPost branch := by
    simpa [lowerPost, transition, targetSupply] using
      lowerContinuation
  have upperContinuation :=
    countContinue_ready_member_monotone
      program branch lowerPost upperPost postOrder nextId
      lowerContinuationNormalized
  let upperTarget : CountConfiguration :=
    { control := .ready nextId, supply := upperPost }
  refine ⟨upperTarget, ?_, ?_, ?_⟩
  · exact ⟨function, branch, nextId, upperReady, branchMember,
      upperEnabled, rfl, rfl, upperContinuation⟩
  · simp [upperTarget, targetControl]
  · intro artifact
    change target.supply artifact ≤ upperPost artifact
    rw [targetSupply]
    exact postOrder artifact

end Tect.Universality
