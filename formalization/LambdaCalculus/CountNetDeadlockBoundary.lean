import LambdaCalculus.CountNetPhaseModel

namespace Tect.Universality

open Tect
open Tect.Semantics

/--
A phase/marking pair has no enabled outgoing catalogue arc when every static
arc from that phase is disabled at the current marking.
-/
def CountNetNoEnabledOutgoing
    (program : Program) (phase : CountNetPhase)
    (supply : ArtifactSupplyVector) : Prop :=
  ∀ arc, arc ∈ programCountNetArcCatalog program →
    arc.source = phase → ¬ arc.Enabled supply

/-- No enabled outgoing catalogue arc implies no count-net successor. -/
theorem countNet_no_successor_of_no_enabled_outgoing
    (program : Program) (phase : CountNetPhase)
    (supply : ArtifactSupplyVector)
    (disabled : CountNetNoEnabledOutgoing program phase supply) :
    ¬ ∃ target,
      CountNetStep program
        { phase := phase, supply := supply } target := by
  rintro ⟨target, step⟩
  cases step with
  | fire member enabled =>
      exact disabled _ member rfl enabled

/--
If no inferred candidate is eligible, then every static dispatch arc from
that branch's dispatch phase is disabled. The branch must have no explicit
target; explicit targets are unconditional arcs instead.
-/
theorem countNet_dispatch_no_enabled_outgoing
    (program : Program) (branch : OutputBranch)
    (noExplicitTarget : branch.next = none)
    (supply : ArtifactSupplyVector)
    (noEnabledCandidate :
      ∀ candidate, candidate ∈ program.functions →
        ¬ (inferredDispatchCountNetArc program branch candidate).Enabled
          supply) :
    CountNetNoEnabledOutgoing program (.dispatch branch) supply := by
  intro arc arcMember sourceEquality enabled
  unfold programCountNetArcCatalog at arcMember
  rcases List.mem_flatMap.mp arcMember with
    ⟨producer, producerMember, innerMember⟩
  rcases List.mem_append.mp innerMember with invocationMember | dispatchMember
  · rcases List.mem_map.mp invocationMember with
      ⟨outputBranch, outputBranchMember, arcEquality⟩
    cases arcEquality
    simp [functionBranchCountNetArc] at sourceEquality
  · rcases List.mem_flatMap.mp dispatchMember with
      ⟨outputBranch, outputBranchMember, branchArcMember⟩
    rcases List.mem_append.mp branchArcMember with
      explicitMember | inferredMember
    · simp [explicitDispatchCountNetArcs, noExplicitTarget] at explicitMember
    · simp [inferredDispatchCountNetArcs, noExplicitTarget] at inferredMember
      rcases List.mem_map.mp inferredMember with
        ⟨candidate, candidateMember, arcEquality⟩
      cases arcEquality
      have branchEquality : outputBranch = branch :=
        CountNetPhase.dispatch.inj sourceEquality
      subst outputBranch
      exact noEnabledCandidate candidate candidateMember enabled

/--
If every declared function sharing an invocation ID is ineligible, then
every invocation arc from that phase is disabled. The explicit condition on
all same-ID functions avoids assuming program well-formedness or unique IDs.
-/
theorem countNet_invoke_no_enabled_outgoing
    (program : Program) (functionId : FunctionId)
    (supply : ArtifactSupplyVector)
    (noEligibleFunctionAtId :
      ∀ function, function ∈ program.functions →
        function.id = functionId →
        countCanExecute program supply function = false) :
    CountNetNoEnabledOutgoing program (.invoke functionId) supply := by
  intro arc arcMember sourceEquality enabled
  unfold programCountNetArcCatalog at arcMember
  rcases List.mem_flatMap.mp arcMember with
    ⟨producer, producerMember, innerMember⟩
  rcases List.mem_append.mp innerMember with invocationMember | dispatchMember
  · rcases List.mem_map.mp invocationMember with
      ⟨branch, branchMember, arcEquality⟩
    cases arcEquality
    have functionIdEquality : producer.id = functionId := by
      simpa [functionBranchCountNetArc] using sourceEquality
    have ineligible :=
      noEligibleFunctionAtId producer producerMember functionIdEquality
    have enabledFunction :=
      (functionBranchCountNetArc_enabled_iff
        program producer branch supply).mp enabled
    simp [ineligible] at enabledFunction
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
          subst arc
          simp [explicitDispatchCountNetArc] at sourceEquality
    · cases next : branch.next with
      | some target =>
          simp [inferredDispatchCountNetArcs, next] at inferredMember
      | none =>
          simp [inferredDispatchCountNetArcs, next] at inferredMember
          rcases List.mem_map.mp inferredMember with
            ⟨candidate, candidateMember, arcEquality⟩
          cases arcEquality
          simp [inferredDispatchCountNetArc] at sourceEquality

/--
A graph executor's completed fallback is a dispatch deadlock in the
phase-expanded net: no inferred destination is eligible, and no explicit
target arc exists.
-/
theorem countNet_completed_branch_is_deadlocked
    (program : Program) (branch : OutputBranch)
    (supply : ArtifactSupplyVector)
    (noExplicitTarget : branch.next = none)
    (completed :
      ControlState.completed ∈ countContinueFromBranch program supply branch) :
    ¬ ∃ target,
      CountNetStep program
        { phase := .dispatch branch, supply := supply } target := by
  have noEnabledCandidate :
      ∀ candidate, candidate ∈ program.functions →
        ¬ (inferredDispatchCountNetArc program branch candidate).Enabled
          supply :=
    (countContinue_completed_iff_no_enabled_dispatch_arc
      program branch supply noExplicitTarget).mp completed
  exact countNet_no_successor_of_no_enabled_outgoing
    program (.dispatch branch) supply
    (countNet_dispatch_no_enabled_outgoing
      program branch noExplicitTarget supply noEnabledCandidate)

/--
A blocked graph configuration at a missing function ID is an invocation
deadlock: the static catalogue contains no invocation arc for that ID.
-/
theorem countNet_missing_function_is_deadlocked
    (program : Program) (functionId : FunctionId)
    (missing : program.findFunction functionId = none)
    (supply : ArtifactSupplyVector) :
    ¬ ∃ target,
      CountNetStep program
        { phase := .invoke functionId, supply := supply } target := by
  apply countNet_no_successor_of_no_enabled_outgoing
  intro arc arcMember sourceEquality enabled
  unfold programCountNetArcCatalog at arcMember
  rcases List.mem_flatMap.mp arcMember with
    ⟨producer, producerMember, innerMember⟩
  rcases List.mem_append.mp innerMember with invocationMember | dispatchMember
  · rcases List.mem_map.mp invocationMember with
      ⟨branch, branchMember, arcEquality⟩
    cases arcEquality
    have functionIdEquality : producer.id = functionId := by
      simpa [functionBranchCountNetArc] using sourceEquality
    have found : program.findFunction functionId = some producer := by
      simp [Program.findFunction, functionIdEquality]
    rw [missing] at found
    cases found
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
          subst arc
          simp [explicitDispatchCountNetArc] at sourceEquality
    · cases next : branch.next with
      | some target =>
          simp [inferredDispatchCountNetArcs, next] at inferredMember
      | none =>
          simp [inferredDispatchCountNetArcs, next] at inferredMember
          rcases List.mem_map.mp inferredMember with
            ⟨candidate, candidateMember, arcEquality⟩
          cases arcEquality
          simp [inferredDispatchCountNetArc] at sourceEquality

end Tect.Universality
