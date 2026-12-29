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

/-- Function IDs are unique when this list of declared IDs is duplicate-free. -/
def ProgramFunctionIdsUnique (program : Program) : Prop :=
  (program.functions.map FunctionDefinition.id).Nodup

private theorem function_eq_of_id_eq_of_members
    (functions : List FunctionDefinition)
    (idsUnique :
      (functions.map FunctionDefinition.id).Nodup)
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
Under unique declared function IDs, an ineligible function has no enabled
invocation arc at its control location.
-/
theorem countNet_invoke_no_enabled_outgoing_of_ineligible
    (program : Program) (function : FunctionDefinition)
    (functionMember : function ∈ program.functions)
    (idsUnique : ProgramFunctionIdsUnique program)
    (supply : ArtifactSupplyVector)
    (ineligible : countCanExecute program supply function = false) :
    CountNetNoEnabledOutgoing program (.invoke function.id) supply := by
  apply countNet_invoke_no_enabled_outgoing
  intro candidate candidateMember candidateId
  have candidateEqual :=
    function_eq_of_id_eq_of_members
      program.functions idsUnique candidate function
      candidateMember functionMember candidateId
  subst candidate
  exact ineligible

/-- A missing function lookup turns a ready count configuration into blocked. -/
theorem countStepConfiguration_missing_function_is_blocked
    (program : Program) (functionId : FunctionId)
    (supply : ArtifactSupplyVector)
    (missing : program.findFunction functionId = none) :
    countStepConfiguration program
        { control := .ready functionId, supply := supply } =
      [{ control := .blocked functionId, supply := supply }] := by
  simp [countStepConfiguration, missing]

/-- An ineligible resolved function turns a ready count configuration into blocked. -/
theorem countStepConfiguration_ineligible_function_is_blocked
    (program : Program) (functionId : FunctionId)
    (function : FunctionDefinition)
    (supply : ArtifactSupplyVector)
    (lookup : program.findFunction functionId = some function)
    (ineligible : countCanExecute program supply function = false) :
    countStepConfiguration program
        { control := .ready functionId, supply := supply } =
      [{ control := .blocked functionId, supply := supply }] := by
  simp [countStepConfiguration, lookup, countExecuteFunction, ineligible]

/-- Blocked count configurations are stable: they do not resume computation. -/
theorem countStepConfiguration_blocked_is_stable
    (program : Program) (functionId : FunctionId)
    (supply : ArtifactSupplyVector) :
    countStepConfiguration program
        { control := .blocked functionId, supply := supply } =
      [{ control := .blocked functionId, supply := supply }] :=
  rfl

/-- Completed count configurations are stable: they do not resume computation. -/
theorem countStepConfiguration_completed_is_stable
    (program : Program) (supply : ArtifactSupplyVector) :
    countStepConfiguration program
        { control := .completed, supply := supply } =
      [{ control := .completed, supply := supply }] :=
  rfl

/--
For a well-formed ID discipline, blocking an invocation because its contract
is ineligible corresponds to an invocation phase with no enabled count-net
arc. The blocked result itself is terminal.
-/
theorem countStepConfiguration_ineligible_is_terminal_net_deadlock
    (program : Program) (functionId : FunctionId)
    (function : FunctionDefinition) (functionMember : function ∈ program.functions)
    (idsUnique : ProgramFunctionIdsUnique program)
    (supply : ArtifactSupplyVector)
    (lookup : program.findFunction functionId = some function)
    (ineligible : countCanExecute program supply function = false) :
    countStepConfiguration program
        { control := .ready functionId, supply := supply } =
      [{ control := .blocked functionId, supply := supply }] ∧
    ¬ ∃ target,
      CountNetStep program
        { phase := .invoke functionId, supply := supply } target := by
  constructor
  · exact countStepConfiguration_ineligible_function_is_blocked
      program functionId function supply lookup ineligible
  · have functionIdEqual : function.id = functionId := by
      have := congrArg (fun result =>
        match result with
        | some value => value.id
        | none => functionId) lookup
      simpa using this
    subst functionId
    exact countNet_no_successor_of_no_enabled_outgoing
      program (.invoke function.id) supply
      (countNet_invoke_no_enabled_outgoing_of_ineligible
        program function functionMember idsUnique supply ineligible)

/--
A failed function lookup corresponds directly to an invocation phase with
no outgoing catalogue arc, because the finite catalogue contains invocation
arcs only for declared functions.
-/
theorem countStepConfiguration_missing_is_terminal_net_deadlock
    (program : Program) (functionId : FunctionId)
    (supply : ArtifactSupplyVector)
    (missing : program.findFunction functionId = none) :
    countStepConfiguration program
        { control := .ready functionId, supply := supply } =
      [{ control := .blocked functionId, supply := supply }] ∧
    ¬ ∃ target,
      CountNetStep program
        { phase := .invoke functionId, supply := supply } target := by
  exact
    ⟨countStepConfiguration_missing_function_is_blocked
        program functionId supply missing,
      countNet_missing_function_is_deadlocked
        program functionId missing supply⟩

/-- Tect's structural well-formedness condition includes unique function IDs. -/
theorem programFunctionIdsUnique_of_wellFormed
    (program : Program) (wellFormed : Program.WellFormed program) :
    ProgramFunctionIdsUnique program := by
  exact wellFormed.2.2.1

/--
For a well-formed program, an ineligible resolved function produces a blocked
count configuration and a genuinely deadlocked invocation phase.
-/
theorem countStepConfiguration_ineligible_wellFormed_is_terminal_net_deadlock
    (program : Program) (functionId : FunctionId)
    (function : FunctionDefinition)
    (functionMember : function ∈ program.functions)
    (wellFormed : Program.WellFormed program)
    (supply : ArtifactSupplyVector)
    (lookup : program.findFunction functionId = some function)
    (ineligible : countCanExecute program supply function = false) :
    countStepConfiguration program
        { control := .ready functionId, supply := supply } =
      [{ control := .blocked functionId, supply := supply }] ∧
    ¬ ∃ target,
      CountNetStep program
        { phase := .invoke functionId, supply := supply } target :=
  countStepConfiguration_ineligible_is_terminal_net_deadlock
    program functionId function functionMember
    (programFunctionIdsUnique_of_wellFormed program wellFormed)
    supply lookup ineligible

end Tect.Universality
