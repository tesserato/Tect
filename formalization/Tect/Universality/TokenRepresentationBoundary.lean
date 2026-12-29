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
Changing a contract occurrence ID cannot change whether a single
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

/--
For any input contract, changing the IDs written on its requirement tokens
does not change matching. The matcher reads each requirement's artifact and
cardinality, but never its declared occurrence ID.
-/
theorem contract_occurrence_ids_do_not_affect_matching
    (program : Program) (requirements : List Token)
    (available : List Token) (used : List TokenId) :
    matchInputs program requirements available used =
      matchInputs program
        (requirements.map (fun token => { token with id := token.id + 1 }))
        available used := by
  induction requirements generalizing available used with
  | nil =>
      rfl
  | cons required remaining ih =>
      simp [matchInputs, ih]

end Tect.Universality
