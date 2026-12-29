import Tect.Semantics.Execution

namespace Tect.Universality

open Tect
open Tect.Semantics

/--
For a single requirement, successful matching depends only on whether an
available occurrence has the required artifact and whether that artifact is
declared. Runtime occurrence ID and cardinality do not affect eligibility.
-/
theorem single_requirement_match_success_iff
    (program : Program) (required : Token) (available : List Token) :
    (matchInputs program [required] available []).isSome =
      (available.any (fun actual => actual.artifact == required.artifact) &&
        (program.findArtifact required.artifact).isSome) := by
  induction available with
  | nil =>
      simp [matchInputs]
  | cons actual rest ih =>
      by_cases matches : actual.artifact == required.artifact
      · simp [matchInputs, matches, artifactKind?]
      · simp [matchInputs, matches, artifactKind?, ih]

/--
Changing the contract occurrence ID cannot change whether a single
requirement is satisfiable. Contract IDs are declaration-slot identifiers,
not values matched against runtime occurrence IDs.
-/
theorem single_requirement_ignores_contract_id
    (program : Program) (required : Token) (newId : TokenId)
    (available : List Token) :
    (matchInputs program [required] available []).isSome =
      (matchInputs program [{ required with id := newId }] available []).isSome := by
  simp [single_requirement_match_success_iff]

/--
Changing every runtime occurrence ID and cardinality while preserving the
artifact sequence cannot change single-requirement eligibility. This is a
one-requirement theorem: repeated requirements additionally use occurrence
IDs to enforce distinctness.
-/
theorem single_requirement_ignores_runtime_metadata
    (program : Program) (required : Token) (available : List Token) :
    (matchInputs program [required] available []).isSome =
      (matchInputs program [required]
        (available.map (fun token =>
          { token with id := token.id + 17, cardinality := .collection })) []).isSome := by
  simp [single_requirement_match_success_iff]

end Tect.Universality
