import Tect.Semantics.Execution
import LambdaCalculus.TokenMonotonicityBoundary

namespace Tect.Universality

open Tect
open Tect.Semantics

/--
An exact artifact-absence guard would make a function eligible precisely
when no occurrence of the designated artifact is present.
-/
def IsExactArtifactAbsenceGuard
    (program : Program) (function : FunctionDefinition)
    (artifact : ArtifactId) : Prop :=
  ∀ state : State,
    canExecute program state function =
      !(state.available.any
        (fun token => token.artifact == artifact))

/--
No positive input contract can implement an exact artifact-absence guard.

Appending the tested artifact preserves successful positive matching, while
the proposed absence predicate changes from true to false. This is a
restriction on direct eligibility guards, not an impossibility result for
every possible encoding of computation.
-/
theorem no_exact_artifact_absence_guard
    (program : Program) (function : FunctionDefinition)
    (artifact : ArtifactId) (state : State) (token : Token)
    (artifactAbsent : ∀ existing ∈ state.available,
      existing.artifact ≠ artifact)
    (tokenHasArtifact : token.artifact = artifact) :
    ¬ IsExactArtifactAbsenceGuard program function artifact := by
  intro exactGuard

  have absentBool :
      state.available.any
        (fun existing => existing.artifact == artifact) = false := by
    induction state.available with
    | nil =>
        rfl
    | cons head tail ih =>
        have headAbsent : (head.artifact == artifact) = false := by
          by_cases matches : head.artifact = artifact
          · exact False.elim
              (artifactAbsent head (by simp) matches)
          · simp [matches]
        have tailAbsent : ∀ existing ∈ tail,
            existing.artifact ≠ artifact := by
          intro existing member
          exact artifactAbsent existing
            (List.mem_cons_of_mem head member)
        simp [headAbsent, ih tailAbsent]

  have eligibleWhenAbsent : canExecute program state function = true := by
    have exactAtAbsent := exactGuard state
    simpa [absentBool] using exactAtAbsent

  have remainsEligible :=
    canExecute_monotone_under_appending
      program state function [token] eligibleWhenAbsent

  have presentBool :
      (state.available ++ [token]).any
        (fun existing => existing.artifact == artifact) = true := by
    simp [tokenHasArtifact]

  have exactAtPresent :=
    exactGuard { state with available := state.available ++ [token] }
  have ineligibleWhenPresent :
      canExecute program
        { state with available := state.available ++ [token] } function
          = false := by
    simpa [presentBool] using exactAtPresent

  simp [ineligibleWhenPresent] at remainsEligible

end Tect.Universality
