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

/--
Every ready successor selected by the count-only macro executor is realized
by exactly two count-net arcs: one invocation arc and one dispatch arc.
This covers both explicit targets and inferred destinations.
-/
theorem countStepConfiguration_ready_successor_has_net_path
    (program : Program) (functionId : FunctionId)
    (function : FunctionDefinition)
    (functionMember : function ∈ program.functions)
    (lookup : program.findFunction functionId = some function)
    (supply : ArtifactSupplyVector)
    (targetId : FunctionId) (successor : CountConfiguration)
    (successorMember :
      successor ∈ countStepConfiguration program
        { control := .ready functionId, supply := supply })
    (successorReady : successor.control = .ready targetId) :
    CountNetPath program
      { phase := .invoke functionId, supply := supply }
      { phase := .invoke targetId, supply := successor.supply } := by
  simp only [countStepConfiguration, lookup] at successorMember
  cases execution :
      countExecuteFunction program supply function with
  | none =>
      simp [execution] at successorMember
  | some branchSuccessors =>
      simp only [execution, List.mem_flatMap] at successorMember
      rcases successorMember with
        ⟨branchSuccessor, branchSuccessorMember, continuationMember⟩
      rcases List.mem_map.mp continuationMember with
        ⟨control, controlMember, successorEquality⟩
      cases successorEquality
      have countExecution := execution
      unfold countExecuteFunction at countExecution
      cases eligible : countCanExecute program supply function with
      | false =>
          simp [eligible] at countExecution
      | true =>
          simp [eligible] at countExecution
          rw [← countExecution] at branchSuccessorMember
          rcases List.mem_map.mp branchSuccessorMember with
            ⟨branch, branchMember, branchSuccessorEquality⟩
          cases branchSuccessorEquality
          cases next : branch.next with
          | some explicitTarget =>
              have controlEquality :
                  ControlState.ready explicitTarget =
                    ControlState.ready targetId := by
                simpa [countContinueFromBranch, next] using controlMember
              have targetEquality : explicitTarget = targetId :=
                (ControlState.ready.ready.inj controlEquality)
              have path :=
                countNet_simulates_explicit_count_branch
                  program function functionMember branch branchMember
                  explicitTarget next supply eligible
              simpa [targetEquality] using path
          | none =>
              let destinations := program.functions.filter (fun candidate =>
                hasDataDependency branch candidate &&
                  countCanExecute program branchSuccessor.1 candidate)
              by_cases destinationsEmpty : destinations.isEmpty
              · simp [countContinueFromBranch, next, destinations,
                  destinationsEmpty] at controlMember
              · have mappedMember :
                    ControlState.ready targetId ∈
                      destinations.map (fun candidate =>
                        ControlState.ready candidate.id) := by
                  simpa [countContinueFromBranch, next, destinations,
                    destinationsEmpty] using controlMember
                rcases List.mem_map.mp mappedMember with
                  ⟨candidate, candidateFilteredMember, controlEquality⟩
                have candidateEquality : candidate.id = targetId :=
                  ControlState.ready.ready.inj controlEquality
                have filtered := List.mem_filter.mp candidateFilteredMember
                have predicates := Bool.and_eq_true.mp filtered.2
                have path :=
                  countNet_simulates_inferred_count_branch
                    program function functionMember branch branchMember
                    next candidate filtered.1 predicates.1
                    supply eligible predicates.2
                simpa [candidateEquality] using path

/--
Expose the static arc witnessing one count-net step. This is the elimination
form used when proving completeness of the phase-expanded catalogue.
-/
theorem CountNetStep.exists_arc
    (program : Program) {source target : CountNetConfiguration}
    (step : CountNetStep program source target) :
    ∃ arc, arc ∈ programCountNetArcCatalog program ∧
      arc.source = source.phase ∧
      target = arc.fire source.supply ∧
      arc.Enabled source.supply := by
  cases step with
  | fire member enabled =>
      exact ⟨arc, member, rfl, rfl, enabled⟩

/--
An arc in the static catalogue whose source is an invocation phase must be
the invocation arc for a declared function and one of its output branches.
-/
theorem countNetCatalog_invoke_source_shape
    (program : Program) (functionId : FunctionId)
    (arc : CountNetArc)
    (member : arc ∈ programCountNetArcCatalog program)
    (source : arc.source = .invoke functionId) :
    ∃ function branch,
      function ∈ program.functions ∧
      function.id = functionId ∧
      branch ∈ functionOutputBranches function ∧
      arc = functionBranchCountNetArc program function branch := by
  unfold programCountNetArcCatalog at member
  rcases List.mem_flatMap.mp member with
    ⟨producer, producerMember, innerMember⟩
  rcases List.mem_append.mp innerMember with invocationMember | dispatchMember
  · rcases List.mem_map.mp invocationMember with
      ⟨branch, branchMember, arcEquality⟩
    cases arcEquality
    have functionIdEquality : producer.id = functionId := by
      simpa [functionBranchCountNetArc] using source
    exact ⟨producer, branch, producerMember, functionIdEquality,
      branchMember, rfl⟩
  · rcases List.mem_flatMap.mp dispatchMember with
      ⟨branch, branchMember, branchArcMember⟩
    rcases List.mem_append.mp branchArcMember with
      explicitMember | inferredMember
    · cases next : branch.next with
      | none =>
          simp [explicitDispatchCountNetArcs, next] at explicitMember
      | some target =>
          simp [explicitDispatchCountNetArcs, next] at explicitMember
          rcases List.mem_singleton.mp explicitMember with arcEquality
          cases arcEquality
          simp [explicitDispatchCountNetArc] at source
    · cases next : branch.next with
      | some target =>
          simp [inferredDispatchCountNetArcs, next] at inferredMember
      | none =>
          simp [inferredDispatchCountNetArcs, next] at inferredMember
          rcases List.mem_map.mp inferredMember with
            ⟨candidate, candidateMember, arcEquality⟩
          cases arcEquality
          simp [inferredDispatchCountNetArc] at source

/--
An arc in the static catalogue whose source is a dispatch phase must be
either the explicit next-target jump or an inferred read-only candidate arc.
-/
theorem countNetCatalog_dispatch_source_shape
    (program : Program) (branch : OutputBranch)
    (arc : CountNetArc)
    (member : arc ∈ programCountNetArcCatalog program)
    (source : arc.source = .dispatch branch) :
    (∃ target, branch.next = some target ∧
      arc = explicitDispatchCountNetArc branch target) ∨
    (∃ candidate, branch.next = none ∧
      candidate ∈ program.functions ∧
      arc = inferredDispatchCountNetArc program branch candidate) := by
  unfold programCountNetArcCatalog at member
  rcases List.mem_flatMap.mp member with
    ⟨producer, producerMember, innerMember⟩
  rcases List.mem_append.mp innerMember with invocationMember | dispatchMember
  · rcases List.mem_map.mp invocationMember with
      ⟨outputBranch, outputBranchMember, arcEquality⟩
    cases arcEquality
    simp [functionBranchCountNetArc] at source
  · rcases List.mem_flatMap.mp dispatchMember with
      ⟨outputBranch, outputBranchMember, branchArcMember⟩
    rcases List.mem_append.mp branchArcMember with
      explicitMember | inferredMember
    · cases next : outputBranch.next with
      | none =>
          simp [explicitDispatchCountNetArcs, next] at explicitMember
      | some target =>
          simp [explicitDispatchCountNetArcs, next] at explicitMember
          rcases List.mem_singleton.mp explicitMember with arcEquality
          cases arcEquality
          have branchEquality : outputBranch = branch :=
            CountNetPhase.dispatch.inj source
          subst outputBranch
          exact Or.inl ⟨target, next, rfl⟩
    · cases next : outputBranch.next with
      | some target =>
          simp [inferredDispatchCountNetArcs, next] at inferredMember
      | none =>
          simp [inferredDispatchCountNetArcs, next] at inferredMember
          rcases List.mem_map.mp inferredMember with
            ⟨candidate, candidateMember, arcEquality⟩
          cases arcEquality
          have branchEquality : outputBranch = branch :=
            CountNetPhase.dispatch.inj source
          subst outputBranch
          exact Or.inr ⟨candidate, next, candidateMember, rfl⟩

end Tect.Universality
