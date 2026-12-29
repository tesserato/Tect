import Tect.Semantics.Execution

namespace Tect.Universality

open Tect
open Tect.Semantics

/--
A runtime pool has unique occurrence identities. This is an explicit
condition on states; the abstract Program well-formedness predicate does not
currently impose it on arbitrary hand-constructed pools.
-/
def RuntimeOccurrenceIdsUnique (available : List Token) : Prop :=
  (available.map Token.id).Nodup

/-- Every occurrence ID in the pool is below the fresh-allocation cursor. -/
def RuntimeCursorFresh (state : State) : Prop :=
  ∀ token ∈ state.available, token.id < state.nextTokenId

/-- The two invariants needed to reason about fresh runtime occurrences. -/
def RuntimeIdentityInvariant (state : State) : Prop :=
  RuntimeOccurrenceIdsUnique state.available ∧ RuntimeCursorFresh state

private def advanceTokenId (nextId : TokenId) (token : Token) : TokenId :=
  max nextId (token.id + 1)

private theorem foldl_advanceTokenId_never_decreases
    (tokens : List Token) (initial : TokenId) :
    initial ≤ tokens.foldl advanceTokenId initial := by
  induction tokens generalizing initial with
  | nil =>
      simp
  | cons token rest inductionHypothesis =>
      simp only [List.foldl_cons]
      exact Nat.le_trans (Nat.le_max_left _ _)
        (inductionHypothesis (max initial (token.id + 1)))

private theorem foldl_advanceTokenId_monotone
    (tokens : List Token) {lower upper : TokenId}
    (initialsOrdered : lower ≤ upper) :
    tokens.foldl advanceTokenId lower ≤
      tokens.foldl advanceTokenId upper := by
  induction tokens generalizing lower upper with
  | nil =>
      exact initialsOrdered
  | cons token rest inductionHypothesis =>
      simp only [List.foldl_cons]
      apply inductionHypothesis
      exact Nat.max_le_max initialsOrdered (Nat.le_refl _)

/--
Every token ID in the seed pool is strictly smaller than the value returned
by nextTokenIdAfter.
-/
theorem token_id_lt_nextTokenIdAfter
    (tokens : List Token) (token : Token)
    (member : token ∈ tokens) :
    token.id < nextTokenIdAfter tokens := by
  induction tokens generalizing token with
  | nil =>
      simp at member
  | cons head rest inductionHypothesis =>
      rcases List.mem_cons.mp member with headEqual | tailMember
      · rw [headEqual]
        unfold nextTokenIdAfter
        simp only [List.foldl_cons]
        have headBound :
            head.id < max 0 (head.id + 1) :=
          Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
            (Nat.le_max_right _ _)
        exact Nat.lt_of_lt_of_le headBound
          (foldl_advanceTokenId_never_decreases rest
            (max 0 (head.id + 1)))
      · unfold nextTokenIdAfter at *
        simp only [List.foldl_cons]
        have tailBound := inductionHypothesis tailMember
        exact Nat.lt_of_lt_of_le tailBound
          (foldl_advanceTokenId_monotone rest (Nat.zero_le _))

/-- Freshening assigns IDs at or above the starting cursor. -/
theorem freshenOutputs_id_lower_bound
    (nextId : TokenId) (outputs : List Token) :
    ∀ token ∈ freshenOutputs nextId outputs, nextId ≤ token.id := by
  induction outputs generalizing nextId with
  | nil =>
      simp [freshenOutputs]
  | cons output rest inductionHypothesis =>
      intro token member
      change token ∈
        { output with id := nextId } ::
          freshenOutputs (nextId + 1) rest at member
      rcases List.mem_cons.mp member with headEqual | tailMember
      · rw [headEqual]
        exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_succ _) 
          (inductionHypothesis (nextId + 1) token tailMember)

/-- Freshening assigns IDs strictly below the advanced cursor. -/
theorem freshenOutputs_id_lt_advanced_cursor
    (nextId : TokenId) (outputs : List Token) :
    ∀ token ∈ freshenOutputs nextId outputs,
      token.id < nextId + outputs.length := by
  induction outputs generalizing nextId with
  | nil =>
      simp [freshenOutputs]
  | cons output rest inductionHypothesis =>
      intro token member
      change token ∈
        { output with id := nextId } ::
          freshenOutputs (nextId + 1) rest at member
      rcases List.mem_cons.mp member with headEqual | tailMember
      · rw [headEqual]
        simp
      · have tailBound :=
          inductionHypothesis (nextId + 1) token tailMember
        omega

/-- Fresh output IDs are unique within one logical application's output list. -/
theorem freshenOutputs_ids_nodup
    (nextId : TokenId) (outputs : List Token) :
    (freshenOutputs nextId outputs).map Token.id |>.Nodup := by
  induction outputs generalizing nextId with
  | nil =>
      simp [freshenOutputs]
  | cons output rest inductionHypothesis =>
      simp only [freshenOutputs, List.map_cons]
      apply List.nodup_cons.mpr
      constructor
      · intro member
        rcases List.mem_map.mp member with ⟨token, tokenMember, tokenIdEqual⟩
        have lowerBound :=
          freshenOutputs_id_lower_bound (nextId + 1) rest token tokenMember
        omega
      · exact inductionHypothesis (nextId + 1)

/-- Cardinality adjustment never changes the IDs assigned by freshening. -/
theorem adjustedOutputs_preserves_ids
    (expanded : Bool) (outputs : List Token) :
    (adjustedOutputs expanded outputs).map Token.id =
      outputs.map Token.id := by
  simp [adjustedOutputs]

end Tect.Universality
