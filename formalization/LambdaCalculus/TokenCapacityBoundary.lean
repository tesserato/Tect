import Tect.Semantics.Execution

namespace Tect.Universality

open Tect
open Tect.Semantics

/--
The portion of the runtime pool still eligible for later requirements in one
input match. Constants remain in the physical pool, but used occurrence IDs
are excluded from this view.
-/
def matcherEligiblePool (used : List TokenId) (available : List Token) :
    List Token :=
  available.filter (fun token => !(used.contains token.id))

/--
A pure eligibility matcher. It removes every token with the selected
occurrence ID from the pool for the duration of this match. Artifact kind,
cardinality, and physical constant retention do not affect its success
condition.
-/
def eligibleArtifactMatch (program : Program) :
    List Token → List Token → Bool
  | [], _ => true
  | required :: remaining, eligible =>
      match eligible.find? (fun actual =>
          actual.artifact == required.artifact) with
      | none => false
      | some actual =>
          if (artifactKind? program actual.artifact).isSome then
            eligibleArtifactMatch program remaining
              (eligible.filter (fun token => token.id != actual.id))
          else
            false

private theorem find?_and_filter
    {α : Type} (values : List α)
    (predicate keep : α → Bool) :
    values.find? (fun value => predicate value && keep value) =
      (values.filter keep).find? predicate := by
  induction values with
  | nil =>
      rfl
  | cons head tail ih =>
      cases predicate head <;> cases keep head <;>
        simp [List.find?, List.filter, ih]

private theorem filter_erase_of_false
    {α : Type} [BEq α] [LawfulBEq α]
    (predicate : α → Bool) (values : List α) (actual : α)
    (actualFiltered : predicate actual = false) :
    (values.erase actual).filter predicate = values.filter predicate := by
  induction values with
  | nil =>
      rfl
  | cons head tail ih =>
      by_cases equal : head == actual
      · have headEquals : head = actual :=
          LawfulBEq.eq_of_beq equal
        subst head
        simp [List.erase, actualFiltered]
      · by_cases included : predicate head = true
        · simp [List.erase, equal, included, ih]
        · have excluded : predicate head = false := by
            cases result : predicate head <;> simp_all
          simp [List.erase, equal, excluded, ih]

private theorem matcherEligiblePool_add_used_id
    (used : List TokenId) (id : TokenId) (available : List Token) :
    matcherEligiblePool (id :: used) available =
      (matcherEligiblePool used available).filter
        (fun token => token.id != id) := by
  induction available with
  | nil =>
      rfl
  | cons token rest ih =>
      simp [matcherEligiblePool, List.contains_cons,
        Bool.not_or, Bool.and_comm, Bool.and_left_comm,
        Bool.and_assoc, ih]

/--
Once an occurrence ID is marked used, it is removed from the eligible pool.
This identity holds for all artifact kinds, including constants, which stay
in the physical available-token pool.
-/
private theorem matcherEligiblePool_consumeMatched
    (used : List TokenId) (actual : Token)
    (kind : ArtifactKind) (available : List Token) :
    matcherEligiblePool (actual.id :: used)
        (consumeMatched kind available actual) =
      (matcherEligiblePool used available).filter
        (fun token => token.id != actual.id) := by
  cases kind with
  | constant =>
      simpa [consumeMatched] using
        matcherEligiblePool_add_used_id used actual.id available
  | variable =>
      have actualFiltered :
          (!(actual.id :: used).contains actual.id) = false := by
        simp
      rw [show consumeMatched .variable available actual =
        available.erase actual by simp [consumeMatched]]
      rw [filter_erase_of_false
        (fun token => !((actual.id :: used).contains token.id))
        available actual actualFiltered]
      exact matcherEligiblePool_add_used_id used actual.id available
  | error =>
      have actualFiltered :
          (!(actual.id :: used).contains actual.id) = false := by
        simp
      rw [show consumeMatched .error available actual =
        available.erase actual by simp [consumeMatched]]
      rw [filter_erase_of_false
        (fun token => !((actual.id :: used).contains token.id))
        available actual actualFiltered]
      exact matcherEligiblePool_add_used_id used actual.id available

/--
Matcher success is exactly the success of the pure eligible-artifact
matcher. This removes artifact-kind-specific pool effects from the
within-contract success analysis while preserving the original first-match
selection rule and declaration checks.
-/
theorem matchInputs_success_iff_eligible_artifact_match
    (program : Program) (requirements : List Token)
    (available : List Token) (used : List TokenId) :
    (matchInputs program requirements available used).isSome =
      eligibleArtifactMatch program requirements
        (matcherEligiblePool used available) := by
  induction requirements generalizing available used with
  | nil =>
      rfl
  | cons required remaining inductionHypothesis =>
      let artifactMatches := fun actual : Token =>
        actual.artifact == required.artifact
      let eligible := matcherEligiblePool used available
      have candidateEqual :
          available.find? (fun actual =>
            artifactMatches actual && !(used.contains actual.id)) =
          eligible.find? artifactMatches := by
        simp [eligible, matcherEligiblePool, artifactMatches,
          find?_and_filter]
      cases candidate :
          eligible.find? artifactMatches with
      | none =>
          simp [matchInputs, eligibleArtifactMatch, candidateEqual,
            candidate, artifactMatches]
      | some actual =>
          cases kindResult :
              artifactKind? program actual.artifact with
          | none =>
              simp [matchInputs, eligibleArtifactMatch, candidateEqual,
                candidate, artifactMatches, kindResult]
          | some kind =>
              have nextEligible :
                  matcherEligiblePool (actual.id :: used)
                    (consumeMatched kind available actual) =
                  eligible.filter
                    (fun token => token.id != actual.id) :=
                matcherEligiblePool_consumeMatched
                  used actual kind available
              have recursive :=
                inductionHypothesis
                  (available := consumeMatched kind available actual)
                  (used := actual.id :: used)
              simpa [matchInputs, eligibleArtifactMatch, candidateEqual,
                candidate, artifactMatches, kindResult,
                nextEligible] using recursive

end Tect.Universality
