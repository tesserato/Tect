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


private def unitaryOccurrence : Token :=
  { id := 50, artifact := 1, cardinality := .unitary }

private def collectionOccurrence : Token :=
  { id := 51, artifact := 1, cardinality := .collection }

/--
The matcher chooses the first eligible occurrence. With one unitary
requirement, reversing two same-artifact occurrences can therefore change
whether matching triggers collection expansion.
-/
theorem matching_order_can_change_collection_expansion :
    (matchInputs multiplicityProgram [requiredCell]
      [unitaryOccurrence, collectionOccurrence] []).map
        (fun result => result.1.2) = some false ∧
    (matchInputs multiplicityProgram [requiredCell]
      [collectionOccurrence, unitaryOccurrence] []).map
        (fun result => result.1.2) = some true := by
  simp [matchInputs, multiplicityProgram, multiplicityArtifact,
    requiredCell, unitaryOccurrence, collectionOccurrence,
    consumeMatched, artifactKind?, Program.findArtifact]


/--
Collapsing two distinct occurrence IDs into one can turn a successful
repeated-input match into a failure. Injectivity is therefore essential in
the runtime-ID renaming theorem.
-/
theorem collapsing_distinct_occurrence_ids_blocks_repeated_inputs :
    matchInputs multiplicityProgram [requiredCell, requiredCell]
      ([firstCell, secondCell].map
        (fun token => { token with id := 40 })) [] = none := by
  simp [matchInputs, multiplicityProgram, multiplicityArtifact,
    requiredCell, firstCell, secondCell, consumeMatched, artifactKind?,
    Program.findArtifact]

end Tect.Universality
