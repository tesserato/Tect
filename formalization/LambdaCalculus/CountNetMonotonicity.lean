import LambdaCalculus.CountNetPhaseModel

namespace Tect.Universality

/--
Every static arc has an upward-closed enabling condition: its static guard
does not depend on the marking, and its input vector is checked by component-
wise lower bounds.
-/
theorem CountNetArc.enabled_monotone
    (arc : CountNetArc) (lower upper : ArtifactSupplyVector)
    (supplyOrder : ArtifactSupplyLE lower upper)
    (enabled : arc.Enabled lower) :
    arc.Enabled upper := by
  refine ⟨enabled.1, ?_⟩
  intro artifact
  exact Nat.le_trans (enabled.2 artifact) (supplyOrder artifact)

/-- The marking produced by an enabled static arc is monotone in its input. -/
theorem CountNetArc.fire_monotone
    (arc : CountNetArc) (lower upper : ArtifactSupplyVector)
    (supplyOrder : ArtifactSupplyLE lower upper) :
    ArtifactSupplyLE
      (arc.transition.fire lower)
      (arc.transition.fire upper) :=
  ArtifactCountTransition.fire_monotone
    arc.transition lower upper supplyOrder

/--
A phase-expanded count-net step can always be replayed from a larger marking.
The same control arc is used, and the resulting marking remains larger.
-/
theorem CountNetStep.monotone
    (program : Program) (phase : CountNetPhase)
    (lower upper : ArtifactSupplyVector)
    (supplyOrder : ArtifactSupplyLE lower upper)
    (target : CountNetConfiguration)
    (step : CountNetStep program
      { phase := phase, supply := lower } target) :
    ∃ upperTarget,
      CountNetStep program
        { phase := phase, supply := upper } upperTarget ∧
      upperTarget.phase = target.phase ∧
      ArtifactSupplyLE target.supply upperTarget.supply := by
  cases step with
  | fire member enabled =>
      refine ⟨CountNetArc.fire arc upper, ?_, ?_, ?_⟩
      · exact CountNetStep.fire member
          (arc.enabled_monotone lower upper supplyOrder enabled)
      · rfl
      · exact arc.fire_monotone lower upper supplyOrder

/--
No static count-net arc can use an exact zero-test as its enabling rule.
This is the general arc-level form of the positive matcher limitation.
-/
theorem CountNetArc.enabled_not_exact_zero_test
    (arc : CountNetArc) (artifact : ArtifactId) :
    ¬ (∀ supply,
      decide (arc.Enabled supply) =
        decide (supply artifact = 0)) := by
  classical
  exact no_monotone_predicate_is_exact_zero_test
    (fun supply => decide (arc.Enabled supply))
    (by
      intro lower upper supplyOrder enabled
      have enabledLower : arc.Enabled lower :=
        of_decide_eq_true enabled
      have enabledUpper :=
        arc.enabled_monotone lower upper supplyOrder enabledLower
      exact of_decide_eq_true enabledUpper)
    artifact

/-- Reflexive-transitive closure of executable count-net arcs. -/
inductive CountNetPath (program : Program) :
    CountNetConfiguration → CountNetConfiguration → Prop where
  | refl (configuration : CountNetConfiguration) :
      CountNetPath program configuration configuration
  | step {source intermediate target : CountNetConfiguration} :
      CountNetStep program source intermediate →
      CountNetPath program intermediate target →
      CountNetPath program source target

/--
A finite executable count-net path can be replayed from any larger marking
at the same starting phase. The replay reaches the same final phase and a
marking that component-wise dominates the original final marking.
-/
theorem CountNetPath.monotone
    (program : Program) {source target : CountNetConfiguration}
    (path : CountNetPath program source target)
    (upper : ArtifactSupplyVector)
    (supplyOrder : ArtifactSupplyLE source.supply upper) :
    ∃ upperTarget,
      CountNetPath program
        { phase := source.phase, supply := upper } upperTarget ∧
      upperTarget.phase = target.phase ∧
      ArtifactSupplyLE target.supply upperTarget.supply := by
  induction path with
  | refl configuration =>
      intro upper supplyOrder
      exact
        ⟨{ phase := configuration.phase, supply := upper },
          CountNetPath.refl _, rfl, supplyOrder⟩
  | @step source intermediate target firstStep remainingSteps inductionHypothesis =>
      intro upper supplyOrder
      obtain ⟨intermediateUpper, firstUpper, intermediatePhaseEqual,
        intermediateSupplyOrder⟩ :=
        CountNetStep.monotone program source.phase source.supply
          upper supplyOrder intermediate firstStep
      let alignedIntermediate : CountNetConfiguration :=
        { phase := intermediate.phase
          supply := intermediateUpper.supply }
      have firstUpperAligned :
          CountNetStep program
            { phase := source.phase, supply := upper }
            alignedIntermediate := by
        simpa [alignedIntermediate, intermediatePhaseEqual] using firstUpper
      obtain ⟨targetUpper, remainingUpper, targetPhaseEqual,
        targetSupplyOrder⟩ :=
        inductionHypothesis intermediateUpper.supply
          intermediateSupplyOrder
      exact
        ⟨targetUpper,
          CountNetPath.step firstUpperAligned remainingUpper,
          targetPhaseEqual, targetSupplyOrder⟩

/-- Reachability of a fixed target phase is upward closed in artifact supply. -/
def CountNetPhaseReachable
    (program : Program) (sourcePhase targetPhase : CountNetPhase)
    (supply : ArtifactSupplyVector) : Prop :=
  ∃ targetSupply,
    CountNetPath program
      { phase := sourcePhase, supply := supply }
      { phase := targetPhase, supply := targetSupply }

/--
If a target control phase is reachable from a marking, it remains reachable
after adding any number of artifact occurrences. The finite trace can be
replayed using the same arcs.
-/
theorem CountNetPhaseReachable.monotone
    (program : Program) (sourcePhase targetPhase : CountNetPhase)
    (lower upper : ArtifactSupplyVector)
    (supplyOrder : ArtifactSupplyLE lower upper)
    (reachable :
      CountNetPhaseReachable program sourcePhase targetPhase lower) :
    CountNetPhaseReachable program sourcePhase targetPhase upper := by
  rcases reachable with ⟨targetSupply, path⟩
  obtain ⟨upperTarget, upperPath, targetPhaseEqual, _⟩ :=
    path.monotone upper supplyOrder
  refine ⟨upperTarget.supply, ?_⟩
  simpa [targetPhaseEqual] using upperPath

/--
No executable finite-trace reachability predicate in the count-net model can
be an exact zero-test. Any successful trace is preserved when the marking is
increased, whereas a zero-test must become false after adding one token.
-/
theorem CountNetPhaseReachable.not_exact_zero_test
    (program : Program) (sourcePhase targetPhase : CountNetPhase)
    (artifact : ArtifactId) :
    ¬ (∀ supply,
      decide (CountNetPhaseReachable
        program sourcePhase targetPhase supply) =
          decide (supply artifact = 0)) := by
  classical
  exact no_monotone_predicate_is_exact_zero_test
    (fun supply => decide (CountNetPhaseReachable
      program sourcePhase targetPhase supply))
    (by
      intro lower upper supplyOrder enabled
      have reachableLower :
          CountNetPhaseReachable program sourcePhase targetPhase lower :=
        of_decide_eq_true enabled
      have reachableUpper :=
        CountNetPhaseReachable.monotone
          program sourcePhase targetPhase lower upper
          supplyOrder reachableLower
      exact of_decide_eq_true reachableUpper)
    artifact

/--
Every executable step uses a source and target phase from the fixed finite
phase universe generated by the program's static arc catalogue.
-/
theorem CountNetStep.endpoints_in_program_phase_universe
    (program : Program) {source target : CountNetConfiguration}
    (step : CountNetStep program source target) :
    source.phase ∈ programCountNetPhaseUniverse program ∧
      target.phase ∈ programCountNetPhaseUniverse program := by
  cases step with
  | fire member enabled =>
      exact programCountNetArc_endpoints_in_phase_universe
        program arc member

end Tect.Universality
