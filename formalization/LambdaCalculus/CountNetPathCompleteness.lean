import LambdaCalculus.CountNetPathSimulation

namespace Tect.Universality

open Tect
open Tect.Semantics

/-- The number of arcs in a finite count-net path. -/
def countNetPathLength {program : Program}
    {source target : CountNetConfiguration} :
    CountNetPath program source target → Nat
  | .refl _ => 0
  | .step _ rest => countNetPathLength rest + 1

/--
A function declared in a program is found by its stable ID when the declared
function IDs are unique.
-/
private theorem findFunction_eq_some_of_member_of_unique_ids
    (functions : List FunctionDefinition)
    (idsUnique : (functions.map FunctionDefinition.id).Nodup)
    (function : FunctionDefinition)
    (member : function ∈ functions) :
    functions.find? (fun candidate => candidate.id == function.id) =
      some function := by
  induction functions with
  | nil =>
      simp at member
  | cons head tail inductionHypothesis =>
      rcases List.nodup_cons.mp idsUnique with
        ⟨headNotTail, tailUnique⟩
      rcases List.mem_cons.mp member with headMember | tailMember
      · subst function
        simp
      · by_cases sameId : head.id = function.id
        · have idInTail : head.id ∈ tail.map FunctionDefinition.id :=
            List.mem_map.mpr ⟨function, tailMember, sameId.symm⟩
          exact False.elim (headNotTail idInTail)
        · have headDoesNotMatch : (head.id == function.id) = false := by
            simp [sameId]
          simp [headDoesNotMatch,
            inductionHypothesis tailUnique tailMember]

/-- A declared function is resolved by lookup in a well-formed program. -/
private theorem findFunction_eq_some_of_member
    (program : Program) (wellFormed : Program.WellFormed program)
    (function : FunctionDefinition)
    (member : function ∈ program.functions) :
    program.findFunction function.id = some function := by
  unfold Program.findFunction
  exact findFunction_eq_some_of_member_of_unique_ids
    program.functions
    (programFunctionIdsUnique_of_wellFormed program wellFormed)
    function member

/--
Every finite phase-net path between invocation phases corresponds to a
finite ready-to-ready path of the count-only graph executor.

The program is required to be well-formed so that an invocation arc at a
function ID belongs to the unique function resolved by graph execution.
-/
theorem CountNetPath.toCountGraphReadyPath
    (program : Program) (wellFormed : Program.WellFormed program)
    {source target : CountNetConfiguration}
    (path : CountNetPath program source target)
    (sourceId targetId : FunctionId)
    (sourcePhase : source.phase = .invoke sourceId)
    (targetPhase : target.phase = .invoke targetId) :
    CountGraphReadyPath program
      { control := .ready sourceId, supply := source.supply }
      { control := .ready targetId, supply := target.supply } := by
  have auxiliary :
      ∀ n (source target : CountNetConfiguration)
        (path : CountNetPath program source target),
        countNetPathLength path = n →
        ∀ sourceId targetId,
          source.phase = .invoke sourceId →
          target.phase = .invoke targetId →
          CountGraphReadyPath program
            { control := .ready sourceId, supply := source.supply }
            { control := .ready targetId, supply := target.supply } := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n inductionHypothesis =>
        intro source target path lengthEqual sourceId targetId
          sourceIsInvoke targetIsInvoke
        cases path with
        | refl configuration =>
            have phaseEquality :
                CountNetPhase.invoke sourceId =
                  CountNetPhase.invoke targetId := by
              calc
                CountNetPhase.invoke sourceId = source.phase :=
                  sourceIsInvoke.symm
                _ = target.phase := rfl
                _ = CountNetPhase.invoke targetId := targetIsInvoke
            have idsEqual : sourceId = targetId :=
              CountNetPhase.invoke.inj phaseEquality
            subst targetId
            exact CountGraphReadyPath.refl rfl
        | @step source intermediate target firstStep remainingSteps =>
            cases remainingSteps with
            | refl configuration =>
                obtain ⟨firstArc, firstArcMember, firstArcSource,
                    intermediateEquality, firstArcEnabled⟩ :=
                  CountNetStep.exists_arc program firstStep
                have firstArcSourceInvoke :
                    firstArc.source = .invoke sourceId :=
                  firstArcSource.trans sourceIsInvoke
                rcases countNetCatalog_invoke_source_shape
                    program sourceId firstArc firstArcMember
                    firstArcSourceInvoke with
                  ⟨function, branch, functionMember, functionIdEquality,
                    branchMember, firstArcEquality⟩
                have intermediateIsDispatch :
                    intermediate.phase = .dispatch branch := by
                  calc
                    intermediate.phase =
                        (firstArc.fire source.supply).phase :=
                      congrArg CountNetConfiguration.phase
                        intermediateEquality
                    _ = .dispatch branch := by
                      simp [CountNetArc.fire, firstArcEquality,
                        functionBranchCountNetArc]
                have impossible :
                    CountNetPhase.dispatch branch =
                      CountNetPhase.invoke targetId :=
                  intermediateIsDispatch.symm.trans targetIsInvoke
                cases impossible
            | @step intermediate afterSecond target secondStep rest =>
                obtain ⟨firstArc, firstArcMember, firstArcSource,
                    intermediateEquality, firstArcEnabled⟩ :=
                  CountNetStep.exists_arc program firstStep
                have firstArcSourceInvoke :
                    firstArc.source = .invoke sourceId :=
                  firstArcSource.trans sourceIsInvoke
                rcases countNetCatalog_invoke_source_shape
                    program sourceId firstArc firstArcMember
                    firstArcSourceInvoke with
                  ⟨function, branch, functionMember, functionIdEquality,
                    branchMember, firstArcEquality⟩
                have intermediateIsDispatch :
                    intermediate.phase = .dispatch branch := by
                  calc
                    intermediate.phase =
                        (firstArc.fire source.supply).phase :=
                      congrArg CountNetConfiguration.phase
                        intermediateEquality
                    _ = .dispatch branch := by
                      simp [CountNetArc.fire, firstArcEquality,
                        functionBranchCountNetArc]
                obtain ⟨secondArc, secondArcMember, secondArcSource,
                    afterSecondEquality, secondArcEnabled⟩ :=
                  CountNetStep.exists_arc program secondStep
                have secondArcSourceDispatch :
                    secondArc.source = .dispatch branch :=
                  secondArcSource.trans intermediateIsDispatch
                have afterSecondIsInvoke :
                    ∃ middleId, afterSecond.phase = .invoke middleId := by
                  rcases countNetCatalog_dispatch_source_shape
                      program branch secondArc secondArcMember
                      secondArcSourceDispatch with
                    | inl explicitCase =>
                        rcases explicitCase with
                          ⟨explicitTarget, nextTarget, secondArcEquality⟩
                        refine ⟨explicitTarget, ?_⟩
                        calc
                          afterSecond.phase =
                              (secondArc.fire intermediate.supply).phase :=
                            congrArg CountNetConfiguration.phase
                              afterSecondEquality
                          _ = .invoke explicitTarget := by
                            simp [CountNetArc.fire, secondArcEquality,
                              explicitDispatchCountNetArc]
                    | inr inferredCase =>
                        rcases inferredCase with
                          ⟨candidate, noExplicitTarget, candidateMember,
                            secondArcEquality⟩
                        refine ⟨candidate.id, ?_⟩
                        calc
                          afterSecond.phase =
                              (secondArc.fire intermediate.supply).phase :=
                            congrArg CountNetConfiguration.phase
                              afterSecondEquality
                          _ = .invoke candidate.id := by
                            simp [CountNetArc.fire, secondArcEquality,
                              inferredDispatchCountNetArc]
                obtain ⟨middleId, afterSecondPhase⟩ :=
                  afterSecondIsInvoke
                have functionLookup :
                    program.findFunction sourceId = some function := by
                  rw [← functionIdEquality]
                  exact findFunction_eq_some_of_member
                    program wellFormed function functionMember
                have firstStepAligned :
                    CountNetStep program
                      { phase := .invoke sourceId,
                        supply := source.supply }
                      intermediate := by
                  simpa [sourceIsInvoke] using firstStep
                have secondStepAligned :
                    CountNetStep program intermediate
                      { phase := .invoke middleId,
                        supply := afterSecond.supply } := by
                  simpa [afterSecondPhase] using secondStep
                have graphSuccessor :=
                  countNet_two_step_reflects_count_ready_successor
                    program sourceId function functionMember
                    (programFunctionIdsUnique_of_wellFormed
                      program wellFormed)
                    functionLookup source.supply middleId
                    afterSecond.supply intermediate
                    firstStepAligned secondStepAligned
                let graphSource : CountConfiguration :=
                  { control := .ready sourceId, supply := source.supply }
                let graphMiddle : CountConfiguration :=
                  { control := .ready middleId, supply := afterSecond.supply }
                have graphEdge :
                    CountGraphReadyStep program graphSource graphMiddle := {
                  sourceId := sourceId
                  targetId := middleId
                  function := function
                  sourceReady := rfl
                  targetReady := rfl
                  functionMember := functionMember
                  lookup := functionLookup
                  successorMember := by
                    simpa [graphSource, graphMiddle] using graphSuccessor
                }
                have restLengthLess : countNetPathLength rest < n := by
                  simp [countNetPathLength] at lengthEqual
                  omega
                have restGraphPath :=
                  inductionHypothesis (countNetPathLength rest)
                    restLengthLess afterSecond target rest rfl
                    middleId targetId afterSecondPhase targetIsInvoke
                have alignedRest :
                    CountGraphReadyPath program graphMiddle
                      { control := .ready targetId, supply := target.supply } := by
                  simpa [graphMiddle] using restGraphPath
                exact CountGraphReadyPath.step graphEdge alignedRest
  exact auxiliary (countNetPathLength path) source target path rfl
    sourceId targetId sourcePhase targetPhase

/--
Exact finite-path correspondence. For a well-formed program, a finite
ready-to-ready graph path exists exactly when the corresponding invocation
phases are connected by a finite phase-net path.
-/
theorem countGraphReadyPath_iff_countNetPath
    (program : Program) (wellFormed : Program.WellFormed program)
    (source target : CountConfiguration)
    (sourceId targetId : FunctionId)
    (sourceReady : source.control = .ready sourceId)
    (targetReady : target.control = .ready targetId) :
    CountGraphReadyPath program source target ↔
      CountNetPath program
        { phase := .invoke sourceId, supply := source.supply }
        { phase := .invoke targetId, supply := target.supply } := by
  constructor
  · intro graphPath
    exact graphPath.toCountNetPath program
      (programFunctionIdsUnique_of_wellFormed program wellFormed)
      sourceId targetId sourceReady targetReady
  · intro netPath
    exact netPath.toCountGraphReadyPath program wellFormed
      sourceId targetId rfl rfl
end Tect.Universality
