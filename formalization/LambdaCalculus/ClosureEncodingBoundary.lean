import LambdaCalculus.TokenRepresentationBoundary
import LambdaCalculus.CountNetMonotonicity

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
/--
Finite-depth execution preserves the per-artifact projection relation.
Consequently, changing only cross-artifact interleaving cannot affect any
control configuration in the bounded execution frontier.
-/
theorem runFuel_preserves_configuration_projection
    (program : Program) (fuel : Nat)
    (left right : List Configuration)
    (same : List.Forall₂ SameConfigurationProjection left right) :
    List.Forall₂ SameConfigurationProjection
      (runFuel program fuel left) (runFuel program fuel right) := by
  induction fuel generalizing left right with
  | zero =>
      simpa [runFuel] using same
  | succ fuel inductionHypothesis =>
      simp only [runFuel]
      exact inductionHypothesis
        (stepMany program left) (stepMany program right)
        (stepMany_preserves_configuration_projection program same)

/--
The two example closure layouts remain indistinguishable after any finite
number of abstract execution transitions.
-/
theorem closure_layouts_runFuel_equivalent
    (program : Program) (fuel : Nat) :
    List.Forall₂ SameConfigurationProjection
      (runFuel program fuel [closureEnvironmentConfigurationXY])
      (runFuel program fuel [closureEnvironmentConfigurationInterleaved]) := by
  exact runFuel_preserves_configuration_projection
    program fuel
    [closureEnvironmentConfigurationXY]
    [closureEnvironmentConfigurationInterleaved]
    (by
      constructor
      · exact ⟨rfl, closure_layouts_same_execution_projection⟩
      · exact List.Forall₂.nil)

/--
A closure descriptor stores a static abstraction site and its captured
environment. The site-only token attempt deliberately omits the environment.
-/
structure ClosureDescriptor where
  site : ArtifactId
  environment : List (ArtifactId × ArtifactId)
  deriving DecidableEq, Repr

/-- A token representation that records only the closure's static site. -/
def siteOnlyClosureToken (closure : ClosureDescriptor) : Token :=
  { id := 0, artifact := closure.site, cardinality := .unitary }

def closureAtSameSiteWithFirstCapture : ClosureDescriptor :=
  { site := 30, environment := [(1, 100)] }

def closureAtSameSiteWithDifferentCapture : ClosureDescriptor :=
  { site := 30, environment := [(1, 101)] }

/--
The site-only encoding collapses two closures whose captured values differ.
It therefore cannot be an injective representation of closures.
-/
theorem site_only_closure_encoding_collapses_environments :
    closureAtSameSiteWithFirstCapture ≠
        closureAtSameSiteWithDifferentCapture ∧
      siteOnlyClosureToken closureAtSameSiteWithFirstCapture =
        siteOnlyClosureToken closureAtSameSiteWithDifferentCapture := by
  decide

/--
Single-input eligibility cannot recover a closure environment from runtime
occurrence ID or cardinality. When the closure site is the same, all such
metadata assignments produce the same eligibility result.
-/
theorem single_input_site_dispatch_ignores_environment_metadata
    (program : Program) (required : Token)
    (left right : ClosureDescriptor)
    (leftId rightId : TokenId)
    (leftCardinality rightCardinality : Cardinality)
    (sameSite : left.site = right.site) :
    (matchInputs program [required]
      [{ id := leftId, artifact := left.site,
         cardinality := leftCardinality }] []).isSome =
    (matchInputs program [required]
      [{ id := rightId, artifact := right.site,
         cardinality := rightCardinality }] []).isSome := by
  simp [single_requirement_match_success_iff, sameSite]

/--
Equality of the per-artifact token projections implies equality of the
artifact-count vectors used by the count-only execution model.
-/
theorem sameArtifactProjection_implies_sameSupply
    {left right : List Token}
    (same : SameArtifactProjection left right) :
    SameArtifactSupply left right := by
  intro artifact
  change
    (left.filter (fun token => token.artifact == artifact)).length =
      (right.filter (fun token => token.artifact == artifact)).length
  exact congrArg List.length (same artifact)

/-- The two closure serializations have identical count-only artifact state. -/
theorem closure_layouts_same_artifact_supply :
    SameArtifactSupply
      closureEnvironmentXY closureEnvironmentInterleaved :=
  sameArtifactProjection_implies_sameSupply
    closure_layouts_same_artifact_projection

/--
The count-only configuration is identical for the two closure serializations,
even though their adjacency-based environment interpretations differ.
Therefore the count projection cannot recover those cross-artifact pairings.
-/
theorem closure_layouts_count_projection_is_noninjective
    (phase : CountNetPhase) :
    ({ phase := phase
       supply := poolArtifactSupply closureEnvironmentXY } :
        CountNetConfiguration) =
      { phase := phase
        supply := poolArtifactSupply closureEnvironmentInterleaved } ∧
    adjacentTokenPairs closureEnvironmentXY ≠
      adjacentTokenPairs closureEnvironmentInterleaved := by
  have supplyEqual :
      poolArtifactSupply closureEnvironmentXY =
        poolArtifactSupply closureEnvironmentInterleaved := by
    funext artifact
    exact closure_layouts_same_artifact_supply artifact
  constructor
  · cases supplyEqual
    rfl
  · exact closure_layouts_have_different_adjacent_pairs

end Tect.Universality
