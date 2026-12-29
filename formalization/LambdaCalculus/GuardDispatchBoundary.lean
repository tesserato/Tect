import Tect.Semantics.Execution

namespace Tect.Universality

open Tect
open Tect.Semantics

private def routeLeft : Token :=
  { id := 0, artifact := 1, cardinality := .unitary }

private def routeRight : Token :=
  { id := 0, artifact := 2, cardinality := .unitary }

private def guardTrue : Token :=
  { id := 0, artifact := 3, cardinality := .unitary }

private def guardFalse : Token :=
  { id := 0, artifact := 4, cardinality := .unitary }

private def guardedArtifacts : List ArtifactDeclaration :=
  [ { id := 1, name := "left-route", kind := .variable }
  , { id := 2, name := "right-route", kind := .variable }
  , { id := 3, name := "true-guard", kind := .variable }
  , { id := 4, name := "false-guard", kind := .variable } ]

private def leftContinuation : FunctionDefinition :=
  { id := 10
    name := "left-continuation"
    consumes := [routeLeft, guardTrue]
    produces := [] }

private def rightContinuation : FunctionDefinition :=
  { id := 11
    name := "right-continuation"
    consumes := [routeRight, guardFalse]
    produces := [] }

private def guardedProgram : Program :=
  { artifacts := guardedArtifacts
    groups := []
    functions := [leftContinuation, rightContinuation]
    entrypoint := 10 }

private def leftBranch : OutputBranch :=
  { outputs := [routeLeft], next := none }

private def rightBranch : OutputBranch :=
  { outputs := [routeRight], next := none }

private def leftWithTrue : State :=
  { available :=
      [ { id := 20, artifact := 1, cardinality := .unitary }
      , { id := 21, artifact := 3, cardinality := .unitary } ] }

private def leftWithFalse : State :=
  { available :=
      [ { id := 20, artifact := 1, cardinality := .unitary }
      , { id := 21, artifact := 4, cardinality := .unitary } ] }

private def rightWithTrue : State :=
  { available :=
      [ { id := 20, artifact := 2, cardinality := .unitary }
      , { id := 21, artifact := 3, cardinality := .unitary } ] }

private def rightWithFalse : State :=
  { available :=
      [ { id := 20, artifact := 2, cardinality := .unitary }
      , { id := 21, artifact := 4, cardinality := .unitary } ] }

/--
With a true guard token, the left branch enables only the left continuation.
The branch-specific route artifact and the guard are both required.
-/
theorem true_guard_selects_left_continuation :
    (continueFromBranch guardedProgram leftWithTrue leftBranch).map
      (fun configuration => configuration.control) =
      [.ready 10] := by
  simp [continueFromBranch, guardedProgram, guardedArtifacts,
    leftContinuation, rightContinuation, leftWithTrue, leftBranch,
    routeLeft, routeRight, guardTrue, guardFalse, hasDataDependency,
    canExecute, matchInputs, artifactKind?, Program.findArtifact]

/--
With a false guard token, the left branch has no eligible continuation.
-/
theorem false_guard_rejects_left_continuation :
    (continueFromBranch guardedProgram leftWithFalse leftBranch).map
      (fun configuration => configuration.control) =
      [.completed] := by
  simp [continueFromBranch, guardedProgram, guardedArtifacts,
    leftContinuation, rightContinuation, leftWithFalse, leftBranch,
    routeLeft, routeRight, guardTrue, guardFalse, hasDataDependency,
    canExecute, matchInputs, artifactKind?, Program.findArtifact]

/--
With a false guard token, the right branch enables only the right continuation.
-/
theorem false_guard_selects_right_continuation :
    (continueFromBranch guardedProgram rightWithFalse rightBranch).map
      (fun configuration => configuration.control) =
      [.ready 11] := by
  simp [continueFromBranch, guardedProgram, guardedArtifacts,
    leftContinuation, rightContinuation, rightWithFalse, rightBranch,
    routeLeft, routeRight, guardTrue, guardFalse, hasDataDependency,
    canExecute, matchInputs, artifactKind?, Program.findArtifact]

/--
With a true guard token, the right branch has no eligible continuation.
-/
theorem true_guard_rejects_right_continuation :
    (continueFromBranch guardedProgram rightWithTrue rightBranch).map
      (fun configuration => configuration.control) =
      [.completed] := by
  simp [continueFromBranch, guardedProgram, guardedArtifacts,
    leftContinuation, rightContinuation, rightWithTrue, rightBranch,
    routeLeft, routeRight, guardTrue, guardFalse, hasDataDependency,
    canExecute, matchInputs, artifactKind?, Program.findArtifact]

end Tect.Universality
