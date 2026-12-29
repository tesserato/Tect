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

/--
The second arc of a two-arc path from a dispatch phase is either an
unconditional explicit jump or an inferred destination whose read-only input
contract is satisfied. In both cases the artifact marking is unchanged.
-/
theorem countNet_dispatch_step_identifies_destination
    (program : Program) (branch : OutputBranch)
    (targetId : FunctionId) (supply targetSupply : ArtifactSupplyVector)
    (step : CountNetStep program
      { phase := .dispatch branch, supply := supply }
      { phase := .invoke targetId, supply := targetSupply }) :
    (∃ explicitTarget, branch.next = some explicitTarget ∧
      explicitTarget = targetId ∧ targetSupply = supply) ∨
    (∃ candidate, branch.next = none ∧
      candidate ∈ program.functions ∧
      candidate.id = targetId ∧
      hasDataDependency branch candidate = true ∧
      countCanExecute program supply candidate = true ∧
      targetSupply = supply) := by
  obtain ⟨arc, arcMember, sourceEquality, targetEquality, enabled⟩ :=
    CountNetStep.exists_arc program step
  rcases countNetCatalog_dispatch_source_shape
      program branch arc arcMember sourceEquality with
    explicitCase | inferredCase
  · rcases explicitCase with ⟨explicitTarget, nextTarget, arcEquality⟩
    have targetPhaseEquality :
        CountNetPhase.invoke targetId =
          CountNetPhase.invoke explicitTarget := by
      have phases := congrArg CountNetConfiguration.phase targetEquality
      simpa [CountNetArc.fire, arcEquality,
        explicitDispatchCountNetArc] using phases
    have targetIdEquality : explicitTarget = targetId :=
      (CountNetPhase.invoke.inj targetPhaseEquality).symm
    have targetSupplyEquality : targetSupply = supply := by
      have supplies := congrArg CountNetConfiguration.supply targetEquality
      simpa [CountNetArc.fire, arcEquality,
        explicitDispatchCountNetArc,
        ArtifactCountTransition.fire] using supplies
    exact Or.inl
      ⟨explicitTarget, nextTarget, targetIdEquality, targetSupplyEquality⟩
  · rcases inferredCase with
      ⟨candidate, noExplicitTarget, candidateMember, arcEquality⟩
    have inferredEnabled :
        (inferredDispatchCountNetArc program branch candidate).Enabled
          supply := by
      simpa [arcEquality] using enabled
    have candidateEligible :=
      (inferredDispatchCountNetArc_enabled_iff
        program branch candidate supply).mp inferredEnabled
    have targetPhaseEquality :
        CountNetPhase.invoke targetId =
          CountNetPhase.invoke candidate.id := by
      have phases := congrArg CountNetConfiguration.phase targetEquality
      simpa [CountNetArc.fire, arcEquality,
        inferredDispatchCountNetArc] using phases
    have targetIdEquality : candidate.id = targetId :=
      (CountNetPhase.invoke.inj targetPhaseEquality).symm
    have targetSupplyEquality : targetSupply = supply := by
      have supplies := congrArg CountNetConfiguration.supply targetEquality
      calc
        targetSupply = (arc.fire supply).supply := supplies
        _ = supply := by
          simpa [CountNetArc.fire, arcEquality] using
            inferredDispatchCountNetArc_fire_preserves_supply
              program branch candidate supply inferredEnabled
    exact Or.inr
      ⟨candidate, noExplicitTarget, candidateMember,
        targetIdEquality, candidateEligible.1, candidateEligible.2,
        targetSupplyEquality⟩

/--
Converse macrostep simulation: every two-arc phase-net path from a resolved
invocation phase through a dispatch phase to another invocation phase is
exactly a ready-to-ready successor of the count-only graph executor.
-/
theorem countNet_two_step_reflects_count_ready_successor
    (program : Program) (functionId : FunctionId)
    (function : FunctionDefinition)
    (functionMember : function ∈ program.functions)
    (idsUnique : ProgramFunctionIdsUnique program)
    (lookup : program.findFunction functionId = some function)
    (supply : ArtifactSupplyVector)
    (targetId : FunctionId) (targetSupply : ArtifactSupplyVector)
    (intermediate : CountNetConfiguration)
    (firstStep : CountNetStep program
      { phase := .invoke functionId, supply := supply } intermediate)
    (secondStep : CountNetStep program intermediate
      { phase := .invoke targetId, supply := targetSupply}) :
    ({ control := ControlState.ready targetId,
       supply := targetSupply } : CountConfiguration) ∈
      countStepConfiguration program
        { control := .ready functionId, supply := supply } := by
  obtain ⟨branch, branchMember, intermediatePhase,
    intermediateSupply, functionEligible⟩ :=
    countNet_invocation_step_identifies_branch
      program functionId function functionMember idsUnique lookup
      supply intermediate firstStep
  let postSupply := countAfterBranchOutputs
    (countAfterFunctionInputs program function supply) branch.outputs
  have alignedSecondStep :
      CountNetStep program
        { phase := .dispatch branch, supply := postSupply }
        { phase := .invoke targetId, supply := targetSupply } := by
    simpa [postSupply, intermediatePhase, intermediateSupply] using secondStep
  rcases countNet_dispatch_step_identifies_destination
      program branch targetId postSupply targetSupply alignedSecondStep with
    explicitCase | inferredCase
  · rcases explicitCase with
      ⟨explicitTarget, nextTarget, targetIdEquality, targetSupplyEquality⟩
    have readyMember :
        ControlState.ready targetId ∈
          countContinueFromBranch program postSupply branch := by
      have explicitReady :
          ControlState.ready explicitTarget ∈
            countContinueFromBranch program postSupply branch := by
        simp [countContinueFromBranch, nextTarget]
      simpa [targetIdEquality] using explicitReady
    exact countStepConfiguration_mem_of_successful_branch
      program functionId function lookup supply branch branchMember
      functionEligible targetId targetSupply postSupply
      targetSupplyEquality readyMember
  · rcases inferredCase with
      ⟨candidate, noExplicitTarget, candidateMember, candidateIdEquality,
        dependency, candidateEligible, targetSupplyEquality⟩
    have candidateEnabled :
        (inferredDispatchCountNetArc program branch candidate).Enabled
          postSupply :=
      (inferredDispatchCountNetArc_enabled_iff
        program branch candidate postSupply).mpr
        ⟨dependency, candidateEligible⟩
    have candidateReady :
        ControlState.ready candidate.id ∈
          countContinueFromBranch program postSupply branch :=
      (countContinue_ready_iff_enabled_dispatch_arc
        program branch postSupply noExplicitTarget candidate.id).mpr
        ⟨candidate, candidateMember, rfl, candidateEnabled⟩
    have readyMember :
        ControlState.ready targetId ∈
          countContinueFromBranch program postSupply branch := by
      simpa [candidateIdEquality] using candidateReady
    exact countStepConfiguration_mem_of_successful_branch
      program functionId function lookup supply branch branchMember
      functionEligible targetId targetSupply postSupply
      targetSupplyEquality readyMember

/--
Exact macrostep correspondence: under the program's unique function-ID
invariant, a ready-to-ready count-graph successor exists exactly when the
phase-expanded net has a two-arc invocation/dispatch path between the
corresponding invocation configurations.
-/
theorem countStep_ready_successor_iff_countNet_two_step
    (program : Program) (functionId : FunctionId)
    (function : FunctionDefinition)
    (functionMember : function ∈ program.functions)
    (idsUnique : ProgramFunctionIdsUnique program)
    (lookup : program.findFunction functionId = some function)
    (supply : ArtifactSupplyVector)
    (targetId : FunctionId) (targetSupply : ArtifactSupplyVector) :
    ({ control := ControlState.ready targetId,
       supply := targetSupply } : CountConfiguration) ∈
        countStepConfiguration program
          { control := .ready functionId, supply := supply } ↔
      ∃ intermediate,
        CountNetStep program
          { phase := .invoke functionId, supply := supply } intermediate ∧
        CountNetStep program intermediate
          { phase := .invoke targetId, supply := targetSupply } := by
  constructor
  · intro successorMember
    have path :=
      countStepConfiguration_ready_successor_has_net_path
        program functionId function functionMember lookup supply
        targetId
        ({ control := ControlState.ready targetId,
           supply := targetSupply } : CountConfiguration)
        successorMember rfl
    cases path with
    | step firstStep remaining =>
        cases remaining with
        | step secondStep finalRefl =>
            exact ⟨_, firstStep, secondStep⟩
  · rintro ⟨intermediate, firstStep, secondStep⟩
    exact countNet_two_step_reflects_count_ready_successor
      program functionId function functionMember idsUnique lookup
      supply targetId targetSupply intermediate firstStep secondStep

/-- Well-formed programs satisfy the ID condition required by macrostep reflection. -/
theorem countStep_ready_successor_iff_countNet_two_step_wellFormed
    (program : Program) (functionId : FunctionId)
    (function : FunctionDefinition)
    (functionMember : function ∈ program.functions)
    (wellFormed : Program.WellFormed program)
    (lookup : program.findFunction functionId = some function)
    (supply : ArtifactSupplyVector)
    (targetId : FunctionId) (targetSupply : ArtifactSupplyVector) :
    ({ control := ControlState.ready targetId,
       supply := targetSupply } : CountConfiguration) ∈
        countStepConfiguration program
          { control := .ready functionId, supply := supply } ↔
      ∃ intermediate,
        CountNetStep program
          { phase := .invoke functionId, supply := supply } intermediate ∧
        CountNetStep program intermediate
          { phase := .invoke targetId, supply := targetSupply } :=
  countStep_ready_successor_iff_countNet_two_step
    program functionId function functionMember
    (programFunctionIdsUnique_of_wellFormed program wellFormed)
    lookup supply targetId targetSupply

end Tect.Universality
