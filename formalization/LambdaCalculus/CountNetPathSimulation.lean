import LambdaCalculus.CountNetMacroCompleteness

namespace Tect.Universality

open Tect
open Tect.Semantics

/--
A ready-to-ready edge of the count-only graph executor, retaining the
resolved function witness needed to relate it to the static arc catalogue.
-/
structure CountGraphReadyStep
    (program : Program) (source target : CountConfiguration) : Prop where
  sourceId : FunctionId
  targetId : FunctionId
  function : FunctionDefinition
  sourceReady : source.control = .ready sourceId
  targetReady : target.control = .ready targetId
  functionMember : function ∈ program.functions
  lookup : program.findFunction sourceId = some function
  successorMember : target ∈ countStepConfiguration program source

/-- Finite sequences of ready-to-ready count-graph steps. -/
inductive CountGraphReadyPath (program : Program) :
    CountConfiguration → CountConfiguration → Prop where
  | refl {configuration : CountConfiguration} {functionId : FunctionId}
      (ready : configuration.control = .ready functionId) :
      CountGraphReadyPath program configuration configuration
  | step {source intermediate target : CountConfiguration}
      (first : CountGraphReadyStep program source intermediate)
      (rest : CountGraphReadyPath program intermediate target) :
      CountGraphReadyPath program source target

/-- Compose two finite count-net paths whose middle markings agree. -/
theorem CountNetPath.trans
    (program : Program) {source intermediate target : CountNetConfiguration}
    (first : CountNetPath program source intermediate)
    (second : CountNetPath program intermediate target) :
    CountNetPath program source target := by
  induction first with
  | refl configuration =>
      exact second
  | step firstStep remainingSteps inductionHypothesis =>
      exact CountNetPath.step firstStep (inductionHypothesis second)

/--
One ready-to-ready graph edge induces a finite phase-net path of exactly two
arcs, preserving the source and target artifact-count vectors.
-/
theorem CountGraphReadyStep.toCountNetPath
    (program : Program) (idsUnique : ProgramFunctionIdsUnique program)
    {source target : CountConfiguration}
    (edge : CountGraphReadyStep program source target) :
    CountNetPath program
      { phase := .invoke edge.sourceId, supply := source.supply }
      { phase := .invoke edge.targetId, supply := target.supply } := by
  exact countStepConfiguration_ready_successor_has_net_path
    program edge.sourceId edge.function edge.functionMember
    edge.lookup source.supply edge.targetId target
    edge.successorMember edge.targetReady

/--
Every finite ready-to-ready count-graph computation is simulated by a finite
phase-net path. Each graph macrostep contributes exactly two net arcs.
-/
theorem CountGraphReadyPath.toCountNetPath
    (program : Program) (idsUnique : ProgramFunctionIdsUnique program)
    {source target : CountConfiguration}
    (path : CountGraphReadyPath program source target) :
    ∀ sourceId targetId,
      source.control = .ready sourceId →
      target.control = .ready targetId →
      CountNetPath program
        { phase := .invoke sourceId, supply := source.supply }
        { phase := .invoke targetId, supply := target.supply } := by
  induction path with
  | refl ready =>
      intro sourceId targetId sourceReady targetReady
      have idsEqual : sourceId = targetId := by
        rw [sourceReady] at targetReady
        exact (ControlState.ready.inj targetReady).symm
      subst targetId
      exact CountNetPath.refl _
  | @step source intermediate target first rest inductionHypothesis =>
      intro sourceId targetId sourceReady targetReady
      have firstSourceReady : source.control = .ready first.sourceId :=
        first.sourceReady
      have firstSourceId : first.sourceId = sourceId := by
        rw [sourceReady] at firstSourceReady
        exact (ControlState.ready.inj firstSourceReady).symm
      have firstTargetReady :
          intermediate.control = .ready first.targetId :=
        first.targetReady
      obtain ⟨middleId, middleSupply⟩ :
          ∃ middleId,
            intermediate.control = .ready middleId := by
        exact ⟨first.targetId, firstTargetReady⟩
      have firstNetPath :=
        first.toCountNetPath program idsUnique
      have restNetPath :=
        inductionHypothesis middleId targetId
          firstTargetReady targetReady
      have firstNetPathAligned :
          CountNetPath program
            { phase := .invoke sourceId, supply := source.supply }
            { phase := .invoke middleId, supply := intermediate.supply } := by
        simpa [firstSourceId, middleId, firstTargetReady] using firstNetPath
      exact CountNetPath.trans program firstNetPathAligned restNetPath

end Tect.Universality
