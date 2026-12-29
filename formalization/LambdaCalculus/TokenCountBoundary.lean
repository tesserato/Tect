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


/--
Reassigning the cardinality of any required token cannot change whether a
multi-input contract matches. Required-token cardinality contributes to the
expansion flag, but not to candidate selection or match success.
-/
private def reassignContractCardinality
    (cardinalityForId : TokenId → Cardinality) (token : Token) : Token :=
  { token with cardinality := cardinalityForId token.id }

theorem matchInputs_success_ignores_contract_cardinality_reassignment
    (program : Program) (requirements : List Token)
    (available : List Token) (used : List TokenId)
    (cardinalityForId : TokenId → Cardinality) :
    (matchInputs program requirements available used).isSome =
      (matchInputs program
        (requirements.map (reassignContractCardinality cardinalityForId))
        available used).isSome := by
  induction requirements generalizing available used with
  | nil =>
      rfl
  | cons required remaining inductionHypothesis =>
      cases candidate : available.find? (fun actual =>
          actual.artifact == required.artifact &&
            !(used.contains actual.id)) with
      | none =>
          simp [matchInputs, candidate, reassignContractCardinality]
      | some actual =>
          cases kind : artifactKind? program actual.artifact with
          | none =>
              simp [matchInputs, candidate, kind,
                reassignContractCardinality]
          | some artifactKind =>
              have recursive :=
                inductionHypothesis
                  (available := consumeMatched artifactKind available actual)
                  (used := actual.id :: used)
              simpa [matchInputs, candidate, kind,
                reassignContractCardinality] using recursive

/--
Artifact demand for an entire contract is independent of every requirement's
occurrence ID and cardinality. Only the artifact sequence contributes to the
count.
-/
theorem artifact_demand_ignores_contract_metadata
    (artifact : ArtifactId) (requirements : List Token)
    (rename : TokenId → TokenId)
    (cardinalityForId : TokenId → Cardinality) :
    artifactDemand artifact
        (requirements.map (fun token =>
          { token with
            id := rename token.id
            cardinality := cardinalityForId token.id })) =
      artifactDemand artifact requirements := by
  simp [artifactDemand, artifactOccurrenceCount]


/-- Filtering out an ID absent from a pool leaves that pool unchanged. -/
private theorem filterTokenId_eq_self
    (tokens : List Token) (id : TokenId)
    (absent : ∀ token ∈ tokens, token.id ≠ id) :
    tokens.filter (fun token => token.id != id) = tokens := by
  induction tokens with
  | nil =>
      rfl
  | cons head rest inductionHypothesis =>
      have headAbsent := absent head (by simp)
      have restAbsent : ∀ token ∈ rest, token.id ≠ id := by
        intro token member
        exact absent token (List.mem_cons_of_mem head member)
      simp [headAbsent, inductionHypothesis restAbsent]

/--
Removing a selected occurrence ID decreases exactly one artifact's supply
when runtime occurrence IDs are globally unique. IDs, rather than token
values, are what the matcher marks as used.
-/
theorem artifact_supply_decrements_for_selected_unique_id
    (artifact : ArtifactId) (available : List Token) (actual : Token)
    (idsUnique : (available.map Token.id).Nodup)
    (actualAvailable : actual ∈ available) :
    artifactSupply artifact
        (available.filter (fun token => token.id != actual.id)) =
      artifactSupply artifact available -
        (if actual.artifact == artifact then 1 else 0) := by
  induction available with
  | nil =>
      simp at actualAvailable
  | cons token rest inductionHypothesis =>
      rcases List.nodup_cons.mp idsUnique with
        ⟨tokenIdAbsent, restIdsUnique⟩
      rcases List.mem_cons.mp actualAvailable with
        actualIsHead | actualInRest
      · subst actual
        have restIdAbsent :
            ∀ candidate ∈ rest, candidate.id ≠ token.id := by
          intro candidate member equality
          apply tokenIdAbsent
          exact List.mem_map.mpr ⟨candidate, member, equality⟩
        have restUnchanged :=
          filterTokenId_eq_self rest token.id restIdAbsent
        simp [artifactSupply, artifactOccurrenceCount, restUnchanged]
      · have tokenIdNeActual : token.id ≠ actual.id := by
          intro equality
          apply tokenIdAbsent
          exact List.mem_map.mpr
            ⟨actual, actualInRest, equality.symm⟩
        have tokenRetained :
            (token.id != actual.id) = true := by
          simp [tokenIdNeActual]
        have filteredCons :
            (token :: rest).filter
              (fun candidate => candidate.id != actual.id) =
            token :: rest.filter
              (fun candidate => candidate.id != actual.id) := by
          simp [tokenRetained]
        have recursive :=
          inductionHypothesis restIdsUnique actualInRest
        by_cases actualMatches : actual.artifact == artifact
        · have restContainsArtifact :
              rest.any (fun candidate => candidate.artifact == artifact) = true := by
            apply List.any_eq_true.mpr
            exact ⟨actual, actualInRest, actualMatches⟩
          have positiveSupply :
              0 < artifactSupply artifact rest := by
            have positiveDecision :
                decide (0 < artifactSupply artifact rest) = true := by
              rw [← artifact_presence_iff_positive_count]
              simpa [artifactSupply] using restContainsArtifact
            exact of_decide_eq_true positiveDecision
          have arithmetic :
              (if token.artifact == artifact then 1 else 0) +
                  artifactSupply artifact rest - 1 =
                (if token.artifact == artifact then 1 else 0) +
                  (artifactSupply artifact rest - 1) :=
            Nat.add_sub_assoc (Nat.le_of_lt positiveSupply)
          calc
            artifactSupply artifact
                ((token :: rest).filter
                  (fun candidate => candidate.id != actual.id)) =
                (if token.artifact == artifact then 1 else 0) +
                  (artifactSupply artifact rest - 1) := by
                    simp [artifactSupply, artifactOccurrenceCount,
                      filteredCons, tokenRetained, recursive, actualMatches]
            _ =
                ((if token.artifact == artifact then 1 else 0) +
                  artifactSupply artifact rest) - 1 :=
                    arithmetic.symm
            _ = artifactSupply artifact (token :: rest) -
                  (if actual.artifact == artifact then 1 else 0) := by
                    simp [artifactSupply, artifactOccurrenceCount,
                      actualMatches]
        · calc
            artifactSupply artifact
                ((token :: rest).filter
                  (fun candidate => candidate.id != actual.id)) =
                (if token.artifact == artifact then 1 else 0) +
                  artifactSupply artifact rest := by
                    simp [artifactSupply, artifactOccurrenceCount,
                      filteredCons, tokenRetained, recursive, actualMatches]
            _ = artifactSupply artifact (token :: rest) -
                  (if actual.artifact == artifact then 1 else 0) := by
                    simp [artifactSupply, artifactOccurrenceCount,
                      actualMatches]

end Tect.Universality
