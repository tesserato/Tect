import LambdaCalculus.CountNetMacroSimulation
import LambdaCalculus.CountNetDeadlockBoundary

namespace Tect.Universality

open Tect
open Tect.Semantics

private theorem function_eq_of_id_eq_of_members
    (functions : List FunctionDefinition)
    (idsUnique : (functions.map FunctionDefinition.id).Nodup)
    (left right : FunctionDefinition)
    (leftMember : left ∈ functions)
    (rightMember : right ∈ functions)
    (sameId : left.id = right.id) :
    left = right := by
  induction functions with
  | nil =>
      simp at leftMember
  | cons head tail inductionHypothesis =>
      rcases List.nodup_cons.mp idsUnique with
        ⟨headNotTail, tailUnique⟩
      rcases List.mem_cons.mp leftMember with leftHead | leftTail
      · rcases List.mem_cons.mp rightMember with rightHead | rightTail
        · rw [leftHead, rightHead]
        · subst left
          have headIdInTail : head.id ∈ tail.map FunctionDefinition.id :=
            List.mem_map.mpr ⟨right, rightTail, sameId⟩
          exact False.elim (headNotTail headIdInTail)
      · rcases List.mem_cons.mp rightMember with rightHead | rightTail
        · subst right
          have headIdInTail : head.id ∈ tail.map FunctionDefinition.id :=
            List.mem_map.mpr ⟨left, leftTail, sameId.symm⟩
          exact False.elim (headNotTail headIdInTail)
        · exact inductionHypothesis tailUnique leftTail rightTail sameId

/--
A successfully selected output branch and ready destination give a member
of the count-only graph successor list.
-/
private theorem countStepConfiguration_mem_of_successful_branch
    (program : Program) (functionId : FunctionId)
    (function : FunctionDefinition)
    (lookup : program.findFunction functionId = some function)
    (supply : ArtifactSupplyVector)
    (branch : OutputBranch)
    (branchMember : branch ∈ functionOutputBranches function)
    (functionEligible :
      countCanExecute program supply function = true)
    (targetId : FunctionId) (targetSupply postSupply : ArtifactSupplyVector)
    (postSupplyEqual : postSupply =
      countAfterBranchOutputs
        (countAfterFunctionInputs program function supply)
        branch.outputs)
    (targetSupplyEqual : targetSupply = postSupply)
    (readyMember :
      ControlState.ready targetId ∈
        countContinueFromBranch program postSupply branch) :
    ({ control := ControlState.ready targetId,
       supply := targetSupply } : CountConfiguration) ∈
      countStepConfiguration program
        { control := .ready functionId, supply := supply } := by
  have execution :
      countExecuteFunction program supply function =
        some ((functionOutputBranches function).map fun outputBranch =>
          (countAfterBranchOutputs
            (countAfterFunctionInputs program function supply)
            outputBranch.outputs, outputBranch)) := by
    simp [countExecuteFunction, functionEligible]
  have branchPairMember :
      (postSupply, branch) ∈
        (functionOutputBranches function).map fun outputBranch =>
          (countAfterBranchOutputs
            (countAfterFunctionInputs program function supply)
            outputBranch.outputs, outputBranch) := by
    apply List.mem_map.mpr
    refine ⟨branch, branchMember, ?_⟩
    exact congrArg (fun marking => (marking, branch))
      postSupplyEqual.symm
  have flatMapMember :
      ({ control := ControlState.ready targetId,
         supply := targetSupply } : CountConfiguration) ∈
        ((functionOutputBranches function).map fun outputBranch =>
          (countAfterBranchOutputs
            (countAfterFunctionInputs program function supply)
            outputBranch.outputs, outputBranch)).flatMap
          (fun successor =>
            (countContinueFromBranch program successor.1 successor.2).map
              (fun control => ({ control := control, supply := successor.1 } :
                CountConfiguration))) := by
    apply List.mem_flatMap.mpr
    refine ⟨(postSupply, branch), branchPairMember, ?_⟩
    apply List.mem_map.mpr
    refine ⟨ControlState.ready targetId, readyMember, ?_⟩
    cases targetSupplyEqual
    rfl
  simpa [countStepConfiguration, lookup, execution] using flatMapMember

/--
The first arc of a two-arc path from an invocation phase identifies the
resolved function, a declared output branch, its positive eligibility, and
the exact post-invocation artifact supply.
-/
theorem countNet_invocation_step_identifies_branch
    (program : Program) (functionId : FunctionId)
    (function : FunctionDefinition)
    (functionMember : function ∈ program.functions)
    (idsUnique : ProgramFunctionIdsUnique program)
    (lookup : program.findFunction functionId = some function)
    (supply : ArtifactSupplyVector)
    (intermediate : CountNetConfiguration)
    (step : CountNetStep program
      { phase := .invoke functionId, supply := supply } intermediate) :
    ∃ branch, branch ∈ functionOutputBranches function ∧
      intermediate.phase = .dispatch branch ∧
      intermediate.supply =
        countAfterBranchOutputs
          (countAfterFunctionInputs program function supply)
          branch.outputs ∧
      countCanExecute program supply function = true := by
  obtain ⟨arc, arcMember, sourceEquality, targetEquality, enabled⟩ :=
    CountNetStep.exists_arc program step
  obtain ⟨owner, branch, ownerMember, ownerId, branchMember, arcEquality⟩ :=
    countNetCatalog_invoke_source_shape
      program functionId arc arcMember sourceEquality
  have ownerEqualsFunction :=
    function_eq_of_id_eq_of_members
      program.functions idsUnique owner function ownerMember
      functionMember ownerId
  cases ownerEqualsFunction
  have invocationEnabled :
      (functionBranchCountNetArc program function branch).Enabled supply := by
    simpa [arcEquality] using enabled
  have eligible :=
    (functionBranchCountNetArc_enabled_iff
      program function branch supply).mp invocationEnabled
  have invocationFiring :=
    functionBranchCountNetArc_fire_eq
      program function branch supply invocationEnabled.2
  have phaseEquality : intermediate.phase = .dispatch branch := by
    calc
      intermediate.phase =
          (CountNetArc.fire arc supply).phase :=
        congrArg CountNetConfiguration.phase targetEquality
      _ = .dispatch branch := by
        simp [CountNetArc.fire, arcEquality, functionBranchCountNetArc]
  have supplyEquality :
      intermediate.supply =
        countAfterBranchOutputs
          (countAfterFunctionInputs program function supply)
          branch.outputs := by
    calc
      intermediate.supply =
          (CountNetArc.fire arc supply).supply :=
        congrArg CountNetConfiguration.supply targetEquality
      _ = countAfterBranchOutputs
          (countAfterFunctionInputs program function supply)
          branch.outputs := by
            simp [CountNetArc.fire, arcEquality, invocationFiring]
  exact ⟨branch, branchMember, phaseEquality, supplyEquality, eligible⟩

end Tect.Universality
