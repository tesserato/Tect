import LambdaCalculus.TokenRepresentationBoundary

namespace Tect.Universality

open Tect
open Tect.Semantics

/--
A candidate flat closure layout: a variable-slot marker followed by the
closure-site marker bound to that slot.
-/
def closureSlotX : Token :=
  { id := 0, artifact := 10, cardinality := .unitary }

def closureSlotY : Token :=
  { id := 2, artifact := 10, cardinality := .unitary }

def closureSiteA : Token :=
  { id := 1, artifact := 20, cardinality := .unitary }

def closureSiteB : Token :=
  { id := 3, artifact := 20, cardinality := .unitary }

/-- Environment layout whose adjacent tokens encode (X ↦ A), (Y ↦ B). -/
def closureEnvironmentXY : List Token :=
  [closureSlotX, closureSiteA, closureSlotY, closureSiteB]

/--
A different interleaving of the same slot and closure-site occurrences.
Under an adjacency-based interpretation it expresses a different pairing.
-/
def closureEnvironmentInterleaved : List Token :=
  [closureSlotX, closureSlotY, closureSiteA, closureSiteB]

/-- Interpret consecutive token pairs as candidate serialized bindings. -/
def adjacentTokenPairs : List Token → List (Token × Token)
  | first :: second :: rest =>
      (first, second) :: adjacentTokenPairs rest
  | _ => []

/--
The two serializations have the same ordered projection for each artifact.
The execution semantics therefore identifies their observable token pools.
-/
theorem closure_layouts_same_artifact_projection :
    SameArtifactProjection
      closureEnvironmentXY closureEnvironmentInterleaved := by
  intro artifact
  by_cases isSlot : artifact = 10
  · subst artifact
    simp [SameArtifactProjection, closureEnvironmentXY,
      closureEnvironmentInterleaved, closureSlotX, closureSlotY,
      closureSiteA, closureSiteB]
  · by_cases isSite : artifact = 20
    · subst artifact
      simp [SameArtifactProjection, closureEnvironmentXY,
        closureEnvironmentInterleaved, closureSlotX, closureSlotY,
        closureSiteA, closureSiteB]
    · have notSlot : (10 : Nat) ≠ artifact :=
        fun equality => isSlot equality.symm
      have notSite : (20 : Nat) ≠ artifact :=
        fun equality => isSite equality.symm
      simp [SameArtifactProjection, closureEnvironmentXY,
        closureEnvironmentInterleaved, closureSlotX, closureSlotY,
        closureSiteA, closureSiteB, notSlot, notSite]

/-- The adjacency interpretation distinguishes the two serializations. -/
theorem closure_layouts_have_different_adjacent_pairs :
    adjacentTokenPairs closureEnvironmentXY ≠
      adjacentTokenPairs closureEnvironmentInterleaved := by
  decide

/-- State corresponding to the first serialized closure environment. -/
def closureEnvironmentStateXY : State :=
  { available := closureEnvironmentXY
    usedConstants := []
    nextTokenId := 4 }

/-- State corresponding to the alternative interleaving. -/
def closureEnvironmentStateInterleaved : State :=
  { available := closureEnvironmentInterleaved
    usedConstants := []
    nextTokenId := 4 }

/--
The runtime projection used by Tect's transition semantics discards the
cross-artifact interleaving that the candidate layout uses for its pairings.
-/
theorem closure_layouts_same_execution_projection :
    SameExecutionProjection
      closureEnvironmentStateXY closureEnvironmentStateInterleaved := by
  constructor
  · rfl
  · exact closure_layouts_same_artifact_projection

/-- Corresponding initial configurations have the same control location. -/
def closureEnvironmentConfigurationXY : Configuration :=
  { control := .ready 0, state := closureEnvironmentStateXY }

/-- Alternative initial configuration with the same per-artifact sequences. -/
def closureEnvironmentConfigurationInterleaved : Configuration :=
  { control := .ready 0, state := closureEnvironmentStateInterleaved }

private theorem forall₂_append
    {α β : Type} (relation : α → β → Prop)
    {leftFirst leftSecond : List α}
    {rightFirst rightSecond : List β}
    (first : List.Forall₂ relation leftFirst rightFirst)
    (second : List.Forall₂ relation leftSecond rightSecond) :
    List.Forall₂ relation (leftFirst ++ leftSecond)
      (rightFirst ++ rightSecond) := by
  induction first with
  | nil =>
      simpa using second
  | cons head tail inductionHypothesis =>
      simp only [List.cons_append]
      exact List.Forall₂.cons head (inductionHypothesis second)

private theorem forall₂_flatMap
    {α β γ δ : Type}
    (relation : α → β → Prop)
    (resultRelation : γ → δ → Prop)
    (leftMap : α → List γ) (rightMap : β → List δ)
    (preserves : ∀ left right, relation left right →
      List.Forall₂ resultRelation (leftMap left) (rightMap right))
    {left : List α} {right : List β}
    (related : List.Forall₂ relation left right) :
    List.Forall₂ resultRelation
      (left.flatMap leftMap) (right.flatMap rightMap) := by
  induction related with
  | nil =>
      simp
  | cons head tail inductionHypothesis =>
      simp only [List.flatMap_cons]
      exact forall₂_append resultRelation
        (preserves _ _ head) inductionHypothesis

/-- One complete transition preserves the closure-layout projection. -/
theorem closure_layouts_one_step_equivalent (program : Program) :
    List.Forall₂ SameConfigurationProjection
      (stepConfiguration program closureEnvironmentConfigurationXY)
      (stepConfiguration program closureEnvironmentConfigurationInterleaved) := by
  apply stepConfiguration_preserves_configuration_projection
  constructor
  · rfl
  · exact closure_layouts_same_execution_projection

private theorem stepMany_preserves_configuration_projection
    (program : Program) {left right : List Configuration}
    (same : List.Forall₂ SameConfigurationProjection left right) :
    List.Forall₂ SameConfigurationProjection
      (stepMany program left) (stepMany program right) :=
  forall₂_flatMap
    SameConfigurationProjection SameConfigurationProjection
    (stepConfiguration program) (stepConfiguration program)
    (by
      intro leftConfiguration rightConfiguration related
      exact stepConfiguration_preserves_configuration_projection
        program leftConfiguration rightConfiguration related)
    same

/--
The interleaving-based closure layouts remain indistinguishable after any
finite number of abstract execution transitions.
-/
theorem closure_layouts_runFuel_equivalent
    (program : Program) (fuel : Nat) :
    List.Forall₂ SameConfigurationProjection
      (runFuel program fuel [closureEnvironmentConfigurationXY])
      (runFuel program fuel [closureEnvironmentConfigurationInterleaved]) := by
  induction fuel with
  | zero =>
      simp [runFuel, SameConfigurationProjection,
        closureEnvironmentConfigurationXY,
        closureEnvironmentConfigurationInterleaved,
        closureEnvironmentStateXY,
        closureEnvironmentStateInterleaved,
        SameExecutionProjection,
        closure_layouts_same_artifact_projection]
  | succ fuel inductionHypothesis =>
      simp only [runFuel]
      exact inductionHypothesis
        (stepMany program [closureEnvironmentConfigurationXY])
        (stepMany program [closureEnvironmentConfigurationInterleaved])
        (stepMany_preserves_configuration_projection program
          (by
            exact List.Forall₂.cons
              (by
                exact ⟨rfl, closure_layouts_same_execution_projection⟩)
              List.Forall₂.nil))

end Tect.Universality
