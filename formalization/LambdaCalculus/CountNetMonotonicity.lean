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
      refine ⟨CountNetArc.fire
        (Classical.choose (show ∃ arc : CountNetArc,
          arc ∈ programCountNetArcCatalog program ∧
            arc.source = phase ∧
            arc.fire lower = target from ?_)) upper, ?_, ?_, ?_⟩
      · exact ⟨_, member, rfl, rfl⟩
      · sorry
      · sorry
      · sorry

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

end Tect.Universality
