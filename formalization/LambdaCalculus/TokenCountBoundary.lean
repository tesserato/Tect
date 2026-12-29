import LambdaCalculus.TokenRepresentationBoundary
import LambdaCalculus.TokenCapacityBoundary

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


/-- Two pools have the same number of available occurrences of every artifact. -/
def SameArtifactSupply (left right : List Token) : Prop :=
  ∀ artifact, artifactSupply artifact left = artifactSupply artifact right

private theorem find?_isSome_eq_any
    {α : Type} (values : List α) (predicate : α → Bool) :
    (values.find? predicate).isSome = values.any predicate := by
  induction values with
  | nil =>
      rfl
  | cons head rest inductionHypothesis =>
      by_cases matches : predicate head = true
      · simp [List.find?, matches]
      · simp [List.find?, matches, inductionHypothesis]

private theorem artifactCandidate_isSome_iff_positive_supply
    (artifact : ArtifactId) (tokens : List Token) :
    (tokens.find? (fun token => token.artifact == artifact)).isSome =
      decide (0 < artifactSupply artifact tokens) := by
  calc
    (tokens.find? (fun token => token.artifact == artifact)).isSome =
        tokens.any (fun token => token.artifact == artifact) :=
      find?_isSome_eq_any tokens _
    _ = decide (0 < artifactSupply artifact tokens) :=
      artifact_presence_iff_positive_count artifact tokens

private theorem artifactCandidate_some_implies_positive_supply
    (artifact : ArtifactId) (tokens : List Token) (actual : Token)
    (found :
      tokens.find? (fun token => token.artifact == artifact) = some actual) :
    0 < artifactSupply artifact tokens := by
  have isSome :
      (tokens.find? (fun token => token.artifact == artifact)).isSome = true := by
    simp [found]
  have positiveDecision :
      decide (0 < artifactSupply artifact tokens) = true := by
    calc
      decide (0 < artifactSupply artifact tokens) =
          (tokens.find? (fun token => token.artifact == artifact)).isSome :=
        (artifactCandidate_isSome_iff_positive_supply artifact tokens).symm
      _ = true := isSome
  exact of_decide_eq_true positiveDecision

private theorem artifactCandidate_none_implies_not_positive_supply
    (artifact : ArtifactId) (tokens : List Token)
    (notFound :
      tokens.find? (fun token => token.artifact == artifact) = none) :
    ¬ 0 < artifactSupply artifact tokens := by
  intro positive
  have isSome :
      (tokens.find? (fun token => token.artifact == artifact)).isSome = true := by
    rw [artifactCandidate_isSome_iff_positive_supply]
    simp [positive]
  simp [notFound] at isSome

private theorem find?_some_mem
    {α : Type} (predicate : α → Bool) (values : List α)
    (actual : α) (found : values.find? predicate = some actual) :
    actual ∈ values := by
  induction values with
  | nil =>
      simp at found
  | cons head rest inductionHypothesis =>
      by_cases matches : predicate head = true
      · have actualEqualsHead : actual = head := by
          simpa [List.find?, matches] using found
        subst actual
        simp
      · have tailFound : rest.find? predicate = some actual := by
          simpa [List.find?, matches] using found
        exact List.mem_cons_of_mem head
          (inductionHypothesis actual tailFound)

private theorem find?_some_satisfies
    {α : Type} (predicate : α → Bool) (values : List α)
    (actual : α) (found : values.find? predicate = some actual) :
    predicate actual = true := by
  induction values with
  | nil =>
      simp at found
  | cons head rest inductionHypothesis =>
      by_cases matches : predicate head = true
      · have actualEqualsHead : actual = head := by
          simpa [List.find?, matches] using found
        simpa [actualEqualsHead] using matches
      · have tailFound : rest.find? predicate = some actual := by
          simpa [List.find?, matches] using found
        exact inductionHypothesis tailFound

private theorem tokenIdsNodup_filter
    (tokens : List Token) (predicate : Token → Bool)
    (idsUnique : (tokens.map Token.id).Nodup) :
    ((tokens.filter predicate).map Token.id).Nodup := by
  induction tokens with
  | nil =>
      simp
  | cons token rest inductionHypothesis =>
      rcases List.nodup_cons.mp idsUnique with
        ⟨headAbsent, restUnique⟩
      by_cases retained : predicate token = true
      · have filteredHeadAbsent :
            token.id ∉ (rest.filter predicate).map Token.id := by
          intro member
          rcases List.mem_map.mp member with
            ⟨candidate, candidateMember, idEquality⟩
          apply headAbsent
          exact List.mem_map.mpr
            ⟨candidate, candidateMember, idEquality⟩
        apply List.nodup_cons.mpr
        exact ⟨filteredHeadAbsent, inductionHypothesis restUnique⟩
      · simpa [List.filter, retained] using
          inductionHypothesis restUnique

/--
With globally unique runtime IDs, match success is determined solely by
per-artifact supply counts. Candidate order and concrete ID values can differ
between pools; each successful match removes exactly one unit of the required
artifact's supply before recursing.
-/
theorem eligibleArtifactMatch_respects_artifact_supply
    (program : Program) (requirements : List Token)
    (left right : List Token)
    (leftIdsUnique : (left.map Token.id).Nodup)
    (rightIdsUnique : (right.map Token.id).Nodup)
    (sameSupply : SameArtifactSupply left right) :
    eligibleArtifactMatch program requirements left =
      eligibleArtifactMatch program requirements right := by
  induction requirements generalizing left right with
  | nil =>
      rfl
  | cons required remaining inductionHypothesis =>
      cases leftCandidate :
          left.find? (fun actual =>
            actual.artifact == required.artifact) with
      | none =>
          have leftNoSupply :=
            artifactCandidate_none_implies_not_positive_supply
              required.artifact left leftCandidate
          have rightNoSupply :
              ¬ 0 < artifactSupply required.artifact right := by
            intro positive
            apply leftNoSupply
            rw [sameSupply required.artifact]
            exact positive
          cases rightCandidate :
              right.find? (fun actual =>
                actual.artifact == required.artifact) with
          | none =>
              simp [eligibleArtifactMatch, leftCandidate, rightCandidate]
          | some rightActual =>
              exact False.elim
                (rightNoSupply
                  (artifactCandidate_some_implies_positive_supply
                    required.artifact right rightActual rightCandidate))
      | some leftActual =>
          have leftPositive :=
            artifactCandidate_some_implies_positive_supply
              required.artifact left leftActual leftCandidate
          have rightPositive :
              0 < artifactSupply required.artifact right := by
            rw [← sameSupply required.artifact]
            exact leftPositive
          cases rightCandidate :
              right.find? (fun actual =>
                actual.artifact == required.artifact) with
          | none =>
              exact False.elim
                ((artifactCandidate_none_implies_not_positive_supply
                  required.artifact right rightCandidate) rightPositive)
          | some rightActual =>
              have leftPredicate :
                  leftActual.artifact == required.artifact = true :=
                find?_some_satisfies
                  (fun actual => actual.artifact == required.artifact)
                  left leftActual leftCandidate
              have rightPredicate :
                  rightActual.artifact == required.artifact = true :=
                find?_some_satisfies
                  (fun actual => actual.artifact == required.artifact)
                  right rightActual rightCandidate
              have leftArtifactEqual :
                  leftActual.artifact = required.artifact :=
                LawfulBEq.eq_of_beq leftPredicate
              have rightArtifactEqual :
                  rightActual.artifact = required.artifact :=
                LawfulBEq.eq_of_beq rightPredicate
              have leftActualMem :
                  leftActual ∈ left :=
                find?_some_mem
                  (fun actual => actual.artifact == required.artifact)
                  left leftActual leftCandidate
              have rightActualMem :
                  rightActual ∈ right :=
                find?_some_mem
                  (fun actual => actual.artifact == required.artifact)
                  right rightActual rightCandidate
              let leftRemaining :=
                left.filter (fun token => token.id != leftActual.id)
              let rightRemaining :=
                right.filter (fun token => token.id != rightActual.id)
              have remainingSupply :
                  SameArtifactSupply leftRemaining rightRemaining := by
                intro artifact
                rw [artifact_supply_decrements_for_selected_unique_id
                  artifact left leftActual leftIdsUnique leftActualMem]
                rw [artifact_supply_decrements_for_selected_unique_id
                  artifact right rightActual rightIdsUnique rightActualMem]
                rw [sameSupply artifact]
                simp [leftArtifactEqual, rightArtifactEqual]
              have leftRemainingIdsUnique :
                  (leftRemaining.map Token.id).Nodup :=
                tokenIdsNodup_filter left
                  (fun token => token.id != leftActual.id) leftIdsUnique
              have rightRemainingIdsUnique :
                  (rightRemaining.map Token.id).Nodup :=
                tokenIdsNodup_filter right
                  (fun token => token.id != rightActual.id) rightIdsUnique
              have recursive :=
                inductionHypothesis leftRemaining rightRemaining
                  leftRemainingIdsUnique rightRemainingIdsUnique
                  remainingSupply
              by_cases declared :
                  (program.findArtifact required.artifact).isSome = true
              · simpa [eligibleArtifactMatch, leftCandidate, rightCandidate,
                  leftArtifactEqual, rightArtifactEqual, artifactKind?,
                  declared, leftRemaining, rightRemaining] using recursive
              · simp [eligibleArtifactMatch, leftCandidate, rightCandidate,
                  leftArtifactEqual, rightArtifactEqual, artifactKind?,
                  declared, leftRemaining, rightRemaining]

/--
For pools with globally unique runtime IDs, the complete matcher has the
same success/failure result whenever every artifact has the same supply
count in both pools. This is the count-only abstraction of multi-input
eligibility; it does not yet characterize the count vector as a demand
inequality against a single pool.
-/
theorem matchInputs_success_respects_artifact_supply
    (program : Program) (requirements : List Token)
    (left right : List Token)
    (leftIdsUnique : (left.map Token.id).Nodup)
    (rightIdsUnique : (right.map Token.id).Nodup)
    (sameSupply : SameArtifactSupply left right) :
    (matchInputs program requirements left []).isSome =
      (matchInputs program requirements right []).isSome := by
  rw [matchInputs_success_iff_eligible_artifact_match,
    matchInputs_success_iff_eligible_artifact_match]
  simpa [matcherEligiblePool] using
    eligibleArtifactMatch_respects_artifact_supply
      program requirements left right leftIdsUnique rightIdsUnique sameSupply


/-- Decrement one artifact's abstract supply count. -/
def decrementArtifactSupply
    (supply : ArtifactId → Nat) (usedArtifact : ArtifactId) :
    ArtifactId → Nat :=
  fun artifact =>
    supply artifact - (if usedArtifact == artifact then 1 else 0)

/-- Every requirement's multiplicity is covered by its artifact supply. -/
def ArtifactDemandCovered
    (requirements : List Token) (supply : ArtifactId → Nat) : Prop :=
  ∀ artifact, artifactDemand artifact requirements ≤ supply artifact

/-- Every artifact named by a requirement has a declaration. -/
def AllRequirementsDeclared
    (program : Program) (requirements : List Token) : Prop :=
  ∀ required ∈ requirements, (program.findArtifact required.artifact).isSome

private theorem artifactDemand_cons
    (artifact : ArtifactId) (required : Token)
    (remaining : List Token) :
    artifactDemand artifact (required :: remaining) =
      (if required.artifact == artifact then 1 else 0) +
        artifactDemand artifact remaining := by
  by_cases matches : required.artifact == artifact <;>
    simp [artifactDemand, artifactOccurrenceCount, matches]

private theorem add_one_le_iff_le_sub_one
    (demand supply : Nat) (positive : 0 < supply) :
    demand + 1 ≤ supply ↔ demand ≤ supply - 1 := by
  cases supply with
  | zero =>
      simp at positive
  | succ supply =>
      simp

/--
A contract's count-capacity condition is preserved exactly when one
occurrence of its head artifact is removed from the supply map.
-/
private theorem artifactDemandCovered_cons_iff
    (required : Token) (remaining : List Token)
    (supply : ArtifactId → Nat)
    (positive : 0 < supply required.artifact) :
    ArtifactDemandCovered (required :: remaining) supply ↔
      ArtifactDemandCovered remaining
        (decrementArtifactSupply supply required.artifact) := by
  constructor
  · intro full artifact
    have demandEquation :=
      artifactDemand_cons artifact required remaining
    by_cases matches : required.artifact == artifact
    · have artifactEquality :
          required.artifact = artifact :=
        LawfulBEq.eq_of_beq matches
      have bound := full artifact
      rw [demandEquation] at bound
      simp [matches] at bound
      have artifactPositive : 0 < supply artifact := by
        simpa [artifactEquality] using positive
      have decreased :=
        (add_one_le_iff_le_sub_one
          (artifactDemand artifact remaining)
          (supply artifact) artifactPositive).mp bound
      simpa [decrementArtifactSupply, matches] using decreased
    · have bound := full artifact
      rw [demandEquation] at bound
      simpa [decrementArtifactSupply, matches] using bound
  · intro remainingCovered artifact
    have demandEquation :=
      artifactDemand_cons artifact required remaining
    by_cases matches : required.artifact == artifact
    · have artifactEquality :
          required.artifact = artifact :=
        LawfulBEq.eq_of_beq matches
      have artifactPositive : 0 < supply artifact := by
        simpa [artifactEquality] using positive
      have decreased := remainingCovered artifact
      have reducedBound :
          artifactDemand artifact remaining ≤ supply artifact - 1 := by
        simpa [decrementArtifactSupply, matches] using decreased
      have bound :=
        (add_one_le_iff_le_sub_one
          (artifactDemand artifact remaining)
          (supply artifact) artifactPositive).mpr reducedBound
      rw [demandEquation]
      simpa [matches] using bound
    · have bound := remainingCovered artifact
      rw [demandEquation]
      simpa [decrementArtifactSupply, matches] using bound

/--
A count-only matcher. It is the abstraction of the concrete first-match
algorithm after runtime occurrence identity has been quotiented away.
-/
def countBasedArtifactMatch (program : Program) :
    List Token → (ArtifactId → Nat) → Bool
  | [], _ => true
  | required :: remaining, supply =>
      if supply required.artifact = 0 then
        false
      else if (program.findArtifact required.artifact).isSome then
        countBasedArtifactMatch program remaining
          (decrementArtifactSupply supply required.artifact)
      else
        false

/--
The count-only matcher succeeds exactly when every artifact demand is
covered and every required artifact is declared.
-/
theorem countBasedArtifactMatch_iff_count_capacity
    (program : Program) (requirements : List Token)
    (supply : ArtifactId → Nat) :
    countBasedArtifactMatch program requirements supply = true ↔
      ArtifactDemandCovered requirements supply ∧
        AllRequirementsDeclared program requirements := by
  induction requirements generalizing supply with
  | nil =>
      simp [countBasedArtifactMatch, ArtifactDemandCovered,
        AllRequirementsDeclared, artifactDemand, artifactOccurrenceCount]
  | cons required remaining inductionHypothesis =>
      have capacityStep :=
        artifactDemandCovered_cons_iff required remaining supply
      constructor
      · intro matched
        by_cases zeroSupply : supply required.artifact = 0
        · simp [countBasedArtifactMatch, zeroSupply] at matched
        · have positiveSupply : 0 < supply required.artifact :=
            Nat.pos_of_ne_zero zeroSupply
          by_cases declared :
              (program.findArtifact required.artifact).isSome = true
          · have recursiveMatch :
                countBasedArtifactMatch program remaining
                  (decrementArtifactSupply supply required.artifact) = true := by
              simpa [countBasedArtifactMatch, zeroSupply, declared] using matched
            have recursiveSpec :=
              (inductionHypothesis
                (supply := decrementArtifactSupply supply required.artifact)).mp
                recursiveMatch
            refine ⟨?_, ?_⟩
            · exact capacityStep.mpr recursiveSpec.1
            · intro token member
              rcases List.mem_cons.mp member with tokenIsHead | tokenIsTail
              · cases tokenIsHead
                exact declared
              · exact recursiveSpec.2 token tokenIsTail
          · simp [countBasedArtifactMatch, zeroSupply, declared] at matched
      · rintro ⟨capacity, declared⟩
        have headDemandPositive :
            0 < artifactDemand required.artifact (required :: remaining) := by
          simp [artifactDemand, artifactOccurrenceCount]
        have positiveSupply :
            0 < supply required.artifact :=
          lt_of_lt_of_le headDemandPositive (capacity required.artifact)
        have nonzeroSupply : supply required.artifact ≠ 0 :=
          Nat.ne_of_gt positiveSupply
        have headDeclared :=
          declared required (by simp)
        have remainingCapacity :=
          (capacityStep positiveSupply).mp capacity
        have remainingDeclared :
            AllRequirementsDeclared program remaining := by
          intro token member
          exact declared token (List.mem_cons_of_mem required member)
        have recursiveMatch :=
          (inductionHypothesis
            (supply := decrementArtifactSupply supply required.artifact)).mpr
            ⟨remainingCapacity, remainingDeclared⟩
        simp [countBasedArtifactMatch, nonzeroSupply,
          headDeclared, recursiveMatch]

/--
For a pool with unique runtime IDs, the concrete eligible-pool matcher is
exactly the count-only matcher instantiated with that pool's artifact counts.
-/
theorem eligibleArtifactMatch_eq_countBased
    (program : Program) (requirements : List Token)
    (available : List Token)
    (idsUnique : (available.map Token.id).Nodup) :
    eligibleArtifactMatch program requirements available =
      countBasedArtifactMatch program requirements
        (fun artifact => artifactSupply artifact available) := by
  induction requirements generalizing available with
  | nil =>
      rfl
  | cons required remaining inductionHypothesis =>
      cases candidate :
          available.find? (fun actual =>
            actual.artifact == required.artifact) with
      | none =>
          have notPositive :=
            artifactCandidate_none_implies_not_positive_supply
              required.artifact available candidate
          have zeroSupply :
              artifactSupply required.artifact available = 0 := by
            by_contra nonzero
            exact notPositive (Nat.pos_of_ne_zero nonzero)
          simp [eligibleArtifactMatch, countBasedArtifactMatch,
            candidate, zeroSupply]
      | some actual =>
          have positiveSupply :=
            artifactCandidate_some_implies_positive_supply
              required.artifact available actual candidate
          have nonzeroSupply :
              artifactSupply required.artifact available ≠ 0 :=
            Nat.ne_of_gt positiveSupply
          have predicateTrue :
              actual.artifact == required.artifact = true :=
            find?_some_satisfies
              (fun token => token.artifact == required.artifact)
              available actual candidate
          have artifactEquality :
              actual.artifact = required.artifact :=
            LawfulBEq.eq_of_beq predicateTrue
          have actualMem :
              actual ∈ available :=
            find?_some_mem
              (fun token => token.artifact == required.artifact)
              available actual candidate
          let remainingPool :=
            available.filter (fun token => token.id != actual.id)
          have remainingIdsUnique :
              (remainingPool.map Token.id).Nodup :=
            tokenIdsNodup_filter available
              (fun token => token.id != actual.id) idsUnique
          have remainingSupply :
              (fun artifact => artifactSupply artifact remainingPool) =
                decrementArtifactSupply
                  (fun artifact => artifactSupply artifact available)
                  required.artifact := by
            funext artifact
            rw [artifact_supply_decrements_for_selected_unique_id
              artifact available actual idsUnique actualMem]
            simp [decrementArtifactSupply, artifactEquality]
          have recursive :=
            inductionHypothesis remainingPool remainingIdsUnique
          by_cases declared :
              (program.findArtifact required.artifact).isSome = true
          · calc
              eligibleArtifactMatch program
                  (required :: remaining) available =
                eligibleArtifactMatch program remaining remainingPool := by
                  simp [eligibleArtifactMatch, candidate, artifactEquality,
                    artifactKind?, declared, remainingPool]
              _ =
                  countBasedArtifactMatch program remaining
                    (fun artifact => artifactSupply artifact remainingPool) :=
                recursive
              _ =
                  countBasedArtifactMatch program remaining
                    (decrementArtifactSupply
                      (fun artifact => artifactSupply artifact available)
                      required.artifact) := by
                rw [remainingSupply]
              _ =
                  countBasedArtifactMatch program
                    (required :: remaining)
                    (fun artifact => artifactSupply artifact available) := by
                simp [countBasedArtifactMatch, nonzeroSupply, declared]
          · simp [eligibleArtifactMatch, countBasedArtifactMatch,
              candidate, artifactEquality, artifactKind?, declared,
              nonzeroSupply, remainingPool]

/--
For a pool with globally unique runtime IDs, multi-input matching succeeds
exactly when every artifact's demand count is covered by its supply count
and each demanded artifact is declared. This is the count-based capacity
characterization for the existing matcher.
-/
theorem matchInputs_success_iff_artifact_count_capacity
    (program : Program) (requirements : List Token)
    (available : List Token)
    (idsUnique : (available.map Token.id).Nodup) :
    (matchInputs program requirements available []).isSome = true ↔
      ArtifactDemandCovered requirements
        (fun artifact => artifactSupply artifact available) ∧
      AllRequirementsDeclared program requirements := by
  rw [matchInputs_success_iff_eligible_artifact_match]
  simp only [matcherEligiblePool]
  rw [eligibleArtifactMatch_eq_countBased
    program requirements available idsUnique]
  exact countBasedArtifactMatch_iff_count_capacity program requirements
    (fun artifact => artifactSupply artifact available)

end Tect.Universality
