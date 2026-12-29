import Tect.Semantics.Execution

namespace Tect.Universality

open Tect
open Tect.Semantics

private def dispatchArtifact : ArtifactDeclaration :=
  { id := 1, name := "dispatch", kind := .variable }

private def dispatchRequirement : Token :=
  { id := 0, artifact := 1, cardinality := .unitary }

private def dispatchFunction : FunctionDefinition :=
  { id := 7
    name := "guarded-continuation"
    consumes := [dispatchRequirement]
    produces := [] }

private def dispatchProgram : Program :=
  { artifacts := [dispatchArtifact]
    groups := []
    functions := [dispatchFunction]
    entrypoint := 7 }

private def dispatchBranch : OutputBranch :=
  { outputs := [dispatchRequirement], next := none }

private def dispatchEnabledState : State :=
  { available := [{ id := 4, artifact := 1, cardinality := .unitary }] }

private def dispatchDisabledState : State :=
  { available := [] }

/--
A downstream function can be enabled by the presence of a required artifact.
This is a state-dependent continuation test using the existing input matcher.
-/
theorem guarded_continuation_enabled_by_token :
    (continueFromBranch dispatchProgram dispatchEnabledState dispatchBranch).map
      (fun configuration => configuration.control) =
      [.ready 7] := by
  simp [continueFromBranch, dispatchProgram, dispatchFunction,
    dispatchBranch, dispatchEnabledState, dispatchArtifact,
    dispatchRequirement, hasDataDependency, canExecute, matchInputs,
    artifactKind?, Program.findArtifact]

/--
The same static branch completes when the required token is absent.
Thus Tect can gate a continuation through ordinary input matching, even though
it does not select among output branches at the branch-construction layer.
-/
theorem guarded_continuation_disabled_without_token :
    (continueFromBranch dispatchProgram dispatchDisabledState dispatchBranch).map
      (fun configuration => configuration.control) =
      [.completed] := by
  simp [continueFromBranch, dispatchProgram, dispatchFunction,
    dispatchBranch, dispatchDisabledState, dispatchArtifact,
    dispatchRequirement, hasDataDependency, canExecute, matchInputs,
    artifactKind?, Program.findArtifact]

end Tect.Universality
