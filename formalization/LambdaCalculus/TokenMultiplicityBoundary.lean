import Tect.Semantics.Execution

namespace Tect.Universality

open Tect
open Tect.Semantics

private def multiplicityArtifact : ArtifactDeclaration :=
  { id := 1, name := "cell", kind := .variable }

private def multiplicityProgram : Program :=
  { artifacts := [multiplicityArtifact]
    groups := []
    functions := []
    entrypoint := 0 }

private def requiredCell : Token :=
  { id := 0, artifact := 1, cardinality := .unitary }

private def firstCell : Token :=
  { id := 40, artifact := 1, cardinality := .unitary }

private def secondCell : Token :=
  { id := 41, artifact := 1, cardinality := .unitary }

/--
One runtime occurrence cannot satisfy two repeated variable requirements.
The first match consumes it, leaving no occurrence for the second.
-/
theorem one_variable_occurrence_cannot_satisfy_two_requirements :
    matchInputs multiplicityProgram [requiredCell, requiredCell]
      [firstCell] [] = none := by
  simp [matchInputs, multiplicityProgram, multiplicityArtifact,
    requiredCell, firstCell, consumeMatched, artifactKind?,
    Program.findArtifact]

/--
Two distinct runtime occurrences can satisfy two repeated variable
requirements. This makes token multiplicity a real resource constraint.
-/
theorem two_variable_occurrences_satisfy_two_requirements :
    matchInputs multiplicityProgram [requiredCell, requiredCell]
      [firstCell, secondCell] [] = some ([], false, []) := by
  simp [matchInputs, multiplicityProgram, multiplicityArtifact,
    requiredCell, firstCell, secondCell, consumeMatched, artifactKind?,
    Program.findArtifact]

/--
Even though constants are not consumed from the pool, one constant occurrence
cannot be reused to satisfy two requirements in a single match: its occurrence
ID is added to the per-match used set.
-/
theorem one_constant_occurrence_cannot_be_reused :
    matchInputs
      { multiplicityProgram with
        artifacts := [{ multiplicityArtifact with kind := .constant }] }
      [requiredCell, requiredCell] [firstCell] [] = none := by
  simp [matchInputs, multiplicityProgram, multiplicityArtifact,
    requiredCell, firstCell, consumeMatched, artifactKind?,
    Program.findArtifact]

end Tect.Universality
