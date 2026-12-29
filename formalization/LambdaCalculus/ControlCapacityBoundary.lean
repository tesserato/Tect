import LambdaCalculus.TokenCountBoundary

namespace Tect.Universality

open Tect
open Tect.Semantics

/--
In a state with unique runtime occurrence IDs, inferred eligibility is
exactly the per-artifact count-capacity condition.
-/
theorem canExecute_iff_artifact_count_capacity
    (program : Program) (state : State)
    (function : FunctionDefinition)
    (idsUnique : (state.available.map Token.id).Nodup) :
    canExecute program state function = true ↔
      ArtifactDemandCovered function.consumes
        (fun artifact => artifactSupply artifact state.available) ∧
      AllRequirementsDeclared program function.consumes := by
  change
    (matchInputs program function.consumes state.available []).isSome = true
      ↔ _
  exact matchInputs_success_iff_artifact_count_capacity
    program function.consumes state.available idsUnique

/--
Two pools with the same per-artifact occurrence counts enable exactly the
same functions, provided both pools have unique runtime occurrence IDs.
-/
theorem canExecute_respects_artifact_supply
    (program : Program) (left right : State)
    (function : FunctionDefinition)
    (leftIdsUnique : (left.available.map Token.id).Nodup)
    (rightIdsUnique : (right.available.map Token.id).Nodup)
    (sameSupply : SameArtifactSupply left.available right.available) :
    canExecute program left function =
      canExecute program right function := by
  have leftCapacity :=
    canExecute_iff_artifact_count_capacity
      program left function leftIdsUnique
  have rightCapacity :=
    canExecute_iff_artifact_count_capacity
      program right function rightIdsUnique
  have capacityEquivalent :
      (ArtifactDemandCovered function.consumes
          (fun artifact => artifactSupply artifact left.available) ∧
        AllRequirementsDeclared program function.consumes) ↔
      (ArtifactDemandCovered function.consumes
          (fun artifact => artifactSupply artifact right.available) ∧
        AllRequirementsDeclared program function.consumes) := by
    constructor
    · rintro ⟨covered, declared⟩
      refine ⟨?_, declared⟩
      intro artifact
      rw [← sameSupply artifact]
      exact covered artifact
    · rintro ⟨covered, declared⟩
      refine ⟨?_, declared⟩
      intro artifact
      rw [sameSupply artifact]
      exact covered artifact
  have sameEligibility :
      (canExecute program left function = true) ↔
        (canExecute program right function = true) :=
    leftCapacity.trans (capacityEquivalent.trans rightCapacity.symm)
  cases leftResult : canExecute program left function <;>
    cases rightResult : canExecute program right function <;>
    simp_all

private theorem list_filter_eq_of_pointwise
    {α : Type} (values : List α)
    (leftPredicate rightPredicate : α → Bool)
    (predicatesAgree : ∀ value,
      leftPredicate value = rightPredicate value) :
    values.filter leftPredicate = values.filter rightPredicate := by
  induction values with
  | nil =>
      rfl
  | cons head rest inductionHypothesis =>
      simp [predicatesAgree head, inductionHypothesis]

/--
If two states have the same artifact supply counts and unique runtime IDs,
then a branch chooses the same continuation control locations from either
state. This covers inferred destinations and explicit next targets.

The theorem concerns control selection only. The physical residual pools,
fresh token IDs, expansion flags, and output cardinalities may still differ.
-/
theorem continueFromBranch_controls_respect_artifact_supply
    (program : Program) (left right : State)
    (branch : OutputBranch)
    (leftIdsUnique : (left.available.map Token.id).Nodup)
    (rightIdsUnique : (right.available.map Token.id).Nodup)
    (sameSupply : SameArtifactSupply left.available right.available) :
    (continueFromBranch program left branch).map
        (fun configuration => configuration.control) =
      (continueFromBranch program right branch).map
        (fun configuration => configuration.control) := by
  cases next : branch.next with
  | some target =>
      simp [continueFromBranch, next]
  | none =>
      let leftPredicate := fun candidate : FunctionDefinition =>
        hasDataDependency branch candidate &&
          canExecute program left candidate
      let rightPredicate := fun candidate : FunctionDefinition =>
        hasDataDependency branch candidate &&
          canExecute program right candidate
      have predicatesAgree : ∀ candidate,
          leftPredicate candidate = rightPredicate candidate := by
        intro candidate
        simp only [leftPredicate, rightPredicate]
        rw [canExecute_respects_artifact_supply
          program left right candidate leftIdsUnique rightIdsUnique
          sameSupply]
      have destinationsAgree :
          program.functions.filter leftPredicate =
            program.functions.filter rightPredicate :=
        list_filter_eq_of_pointwise program.functions
          leftPredicate rightPredicate predicatesAgree
      simp [continueFromBranch, next, leftPredicate, rightPredicate,
        destinationsAgree]

end Tect.Universality
