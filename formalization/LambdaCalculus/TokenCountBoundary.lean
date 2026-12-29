import LambdaCalculus.TokenRepresentationBoundary

namespace Tect.Universality

open Tect
open Tect.Semantics

/--
Number of runtime occurrences of one artifact in a token pool. Occurrence
identity and cardinality metadata are deliberately ignored.
-/
def artifactOccurrenceCount
    (artifact : ArtifactId) (tokens : List Token) : Nat :=
  (tokens.filter (fun token => token.artifact == artifact)).length

/-- An artifact is present exactly when its occurrence count is positive. -/
theorem artifact_presence_iff_positive_count
    (artifact : ArtifactId) (tokens : List Token) :
    tokens.any (fun token => token.artifact == artifact) =
      decide (0 < artifactOccurrenceCount artifact tokens) := by
  induction tokens with
  | nil =>
      simp [artifactOccurrenceCount]
  | cons token rest inductionHypothesis =>
      by_cases matches : token.artifact == artifact
      · simp [artifactOccurrenceCount, matches]
      · simp [artifactOccurrenceCount, matches, inductionHypothesis]

/--
Supply available for an artifact in a runtime pool.
-/
abbrev artifactSupply := artifactOccurrenceCount

/--
Demand for an artifact in an input contract.
-/
abbrev artifactDemand := artifactOccurrenceCount

/--
For a single requirement, successful matching is equivalent to sufficient
artifact supply and a declared artifact. The demand is exactly one occurrence;
runtime IDs and cardinality do not participate in this base case.
-/
theorem single_requirement_match_iff_count_capacity
    (program : Program) (required : Token) (available : List Token) :
    (matchInputs program [required] available []).isSome =
      decide
        (artifactDemand required.artifact [required] ≤
          artifactSupply required.artifact available) &&
        (program.findArtifact required.artifact).isSome := by
  rw [single_requirement_match_success_iff]
  rw [artifact_presence_iff_positive_count]
  simp [artifactSupply, artifactDemand, artifactOccurrenceCount]

/--
Artifact supply is invariant under reassignment of runtime occurrence IDs
and cardinality metadata. These fields do not encode additional supply.
-/
theorem artifact_supply_ignores_runtime_metadata
    (artifact : ArtifactId) (available : List Token)
    (rename : TokenId → TokenId)
    (reassignCardinality : Token → Cardinality) :
    artifactSupply artifact
      (available.map (fun token =>
        { token with id := rename token.id,
          cardinality := reassignCardinality token })) =
      artifactSupply artifact available := by
  simp [artifactSupply, artifactOccurrenceCount]

/--
The one-input capacity theorem is independent of the requested token's
declared occurrence ID and cardinality.
-/
theorem single_requirement_capacity_ignores_contract_metadata
    (program : Program) (required : Token) (newId : TokenId)
    (newCardinality : Cardinality) (available : List Token) :
    (matchInputs program [required] available []).isSome =
      (matchInputs program
        [{ required with id := newId, cardinality := newCardinality }]
        available []).isSome := by
  simp [single_requirement_match_iff_count_capacity,
    artifactDemand, artifactOccurrenceCount]

end Tect.Universality
