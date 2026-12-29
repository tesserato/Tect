import LambdaCalculus.CountNetMonotonicity
import LambdaCalculus.CountTransitionModel

namespace Tect.Universality

open Tect
open Tect.Semantics

/-- Compose two enabled count-net steps into a finite path. -/
theorem countNet_two_step_path
    (program : Program)
    (source intermediate target : CountNetConfiguration)
    (first : CountNetStep program source intermediate)
    (second : CountNetStep program intermediate target) :
    CountNetPath program source target :=
  CountNetPath.step first (CountNetPath.step second (CountNetPath.refl target))

/--
An invocation followed by an explicit next target is represented by two
count-net arcs: consume/produce at invocation, then a zero-effect dispatch
jump. The final marking is exactly the count-model branch result.
-/
theorem countNet_simulates_explicit_count_branch
    (program : Program) (function : FunctionDefinition)
    (functionMember : function ∈ program.functions)
    (branch : OutputBranch)
    (branchMember : branch ∈ functionOutputBranches function)
    (target : FunctionId) (nextTarget : branch.next = some target)
    (supply : ArtifactSupplyVector)
    (eligible : countCanExecute program supply function = true) :
    CountNetPath program
      { phase := .invoke function.id, supply := supply }
      { phase := .invoke target,
        supply := countAfterBranchOutputs
          (countAfterFunctionInputs program function supply)
          branch.outputs } := by
  have invocationEnabled :=
    (functionBranchCountNetArc_enabled_iff
      program function branch supply).mp eligible
  have invocationStep :=
    countNet_invoke_step program function functionMember
      branch branchMember supply eligible
  have invocationFire :
      (functionBranchCountNetArc program function branch).transition.fire
          supply =
        countAfterBranchOutputs
          (countAfterFunctionInputs program function supply)
          branch.outputs :=
    functionBranchCountNetArc_fire_eq
      program function branch supply invocationEnabled.2
  have firstStep :
      CountNetStep program
        { phase := .invoke function.id, supply := supply }
        { phase := .dispatch branch,
          supply := countAfterBranchOutputs
            (countAfterFunctionInputs program function supply)
            branch.outputs } := by
    simpa [CountNetArc.fire, functionBranchCountNetArc,
      invocationFire] using invocationStep
  have dispatchStepRaw :=
    countNet_explicit_dispatch_step
      program function functionMember branch branchMember
      target nextTarget
      (countAfterBranchOutputs
        (countAfterFunctionInputs program function supply)
        branch.outputs)
  have secondStep :
      CountNetStep program
        { phase := .dispatch branch,
          supply := countAfterBranchOutputs
            (countAfterFunctionInputs program function supply)
            branch.outputs }
        { phase := .invoke target,
          supply := countAfterBranchOutputs
            (countAfterFunctionInputs program function supply)
            branch.outputs } := by
    simpa [CountNetArc.fire, explicitDispatchCountNetArc,
      ArtifactCountTransition.fire] using dispatchStepRaw
  exact countNet_two_step_path program _ _ _ firstStep secondStep

/--
An invocation followed by an inferred destination is represented by an
invocation arc and a read-only dispatch arc. The dispatch arc preserves the
post-invocation marking, so the endpoint equals the count-model successor.
-/
theorem countNet_simulates_inferred_count_branch
    (program : Program) (function : FunctionDefinition)
    (functionMember : function ∈ program.functions)
    (branch : OutputBranch)
    (branchMember : branch ∈ functionOutputBranches function)
    (noExplicitTarget : branch.next = none)
    (candidate : FunctionDefinition)
    (candidateMember : candidate ∈ program.functions)
    (dependency : hasDataDependency branch candidate = true)
    (supply : ArtifactSupplyVector)
    (functionEligible : countCanExecute program supply function = true)
    (candidateEligible :
      countCanExecute program
        (countAfterBranchOutputs
          (countAfterFunctionInputs program function supply)
          branch.outputs) candidate = true) :
    CountNetPath program
      { phase := .invoke function.id, supply := supply }
      { phase := .invoke candidate.id,
        supply := countAfterBranchOutputs
          (countAfterFunctionInputs program function supply)
          branch.outputs } := by
  have invocationEnabled :=
    (functionBranchCountNetArc_enabled_iff
      program function branch supply).mp functionEligible
  have invocationStep :=
    countNet_invoke_step program function functionMember
      branch branchMember supply functionEligible
  have invocationFire :
      (functionBranchCountNetArc program function branch).transition.fire
          supply =
        countAfterBranchOutputs
          (countAfterFunctionInputs program function supply)
          branch.outputs :=
    functionBranchCountNetArc_fire_eq
      program function branch supply invocationEnabled.2
  have firstStep :
      CountNetStep program
        { phase := .invoke function.id, supply := supply }
        { phase := .dispatch branch,
          supply := countAfterBranchOutputs
            (countAfterFunctionInputs program function supply)
            branch.outputs } := by
    simpa [CountNetArc.fire, functionBranchCountNetArc,
      invocationFire] using invocationStep
  let postSupply := countAfterBranchOutputs
    (countAfterFunctionInputs program function supply) branch.outputs
  have dispatchEnabled :=
    (inferredDispatchCountNetArc_enabled_iff
      program branch candidate postSupply).mpr
      ⟨dependency, candidateEligible⟩
  have dispatchStepRaw :=
    countNet_inferred_dispatch_step
      program function functionMember branch branchMember
      noExplicitTarget candidate candidateMember postSupply
      dependency candidateEligible
  have dispatchFire :
      (inferredDispatchCountNetArc program branch candidate).transition.fire
          postSupply = postSupply :=
    inferredDispatchCountNetArc_fire_preserves_supply
      program branch candidate postSupply dispatchEnabled
  have secondStep :
      CountNetStep program
        { phase := .dispatch branch, supply := postSupply }
        { phase := .invoke candidate.id, supply := postSupply } := by
    simpa [postSupply, CountNetArc.fire, dispatchFire] using dispatchStepRaw
  simpa [postSupply] using
    countNet_two_step_path program _ _ _ firstStep secondStep

end Tect.Universality
