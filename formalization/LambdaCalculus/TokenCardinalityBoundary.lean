import Tect.Semantics.Execution

namespace Tect.Universality

open Tect
open Tect.Semantics

/-- Flip unitary and collection cardinality without changing token identity. -/
private def flipRuntimeCardinality (token : Token) : Token :=
  { token with
    cardinality :=
      match token.cardinality with
      | .unitary => .collection
      | .collection => .unitary }

private theorem flipRuntimeCardinality_injective :
    Function.Injective flipRuntimeCardinality := by
  intro left right equality
  cases left with
  | mk leftId leftArtifact leftCardinality =>
      cases right with
      | mk rightId rightArtifact rightCardinality =>
          cases leftCardinality <;> cases rightCardinality <;>
            simp [flipRuntimeCardinality] at equality <;>
            cases equality <;> rfl

private theorem erase_map_injective
    (transform : Token → Token)
    (injective : Function.Injective transform)
    (tokens : List Token) (actual : Token) :
    (tokens.map transform).erase (transform actual) =
      (tokens.erase actual).map transform := by
  induction tokens with
  | nil =>
      rfl
  | cons token rest ih =>
      by_cases equal : token == actual
      · have tokenEqualsActual : token = actual :=
          LawfulBEq.eq_of_beq equal
        subst token
        simp [List.erase]
      · have transformedUnequal :
            (transform token == transform actual) = false := by
          cases comparison : (transform token == transform actual) with
          | false =>
              rfl
          | true =>
              have transformedEqual :
                  transform token = transform actual :=
                LawfulBEq.eq_of_beq comparison
              have originalEqual : token = actual :=
                injective transformedEqual
              exact False.elim (equal (by simpa [originalEqual]))
        simp [List.erase, equal, transformedUnequal, ih]

private theorem find?_map_cardinality_flip
    (predicate : Token → Bool) (tokens : List Token)
    (stable : ∀ token,
      predicate (flipRuntimeCardinality token) = predicate token) :
    (tokens.map flipRuntimeCardinality).find? predicate =
      (tokens.find? predicate).map flipRuntimeCardinality := by
  induction tokens with
  | nil =>
      rfl
  | cons token rest ih =>
      by_cases matches : predicate token = true
      · simp [List.find?, matches, stable]
      · simp [List.find?, matches, stable, ih]

private theorem consumeMatched_cardinality_flip
    (kind : ArtifactKind) (available : List Token) (actual : Token) :
    consumeMatched kind
        (available.map flipRuntimeCardinality)
        (flipRuntimeCardinality actual) =
      (consumeMatched kind available actual).map
        flipRuntimeCardinality := by
  cases kind with
  | constant =>
      rfl
  | variable =>
      simp [consumeMatched, erase_map_injective
        flipRuntimeCardinality flipRuntimeCardinality_injective]
  | error =>
      simp [consumeMatched, erase_map_injective
        flipRuntimeCardinality flipRuntimeCardinality_injective]

/--
Input-match success is unchanged when every runtime token's cardinality is
flipped. Cardinality can change the expansion flag returned by the matcher,
but it cannot change whether the positive input contract matches.
-/
theorem matchInputs_success_ignores_cardinality_flip
    (program : Program) (requirements : List Token)
    (available : List Token) (used : List TokenId) :
    (matchInputs program requirements available used).isSome =
      (matchInputs program requirements
        (available.map flipRuntimeCardinality) used).isSome := by
  induction requirements generalizing available used with
  | nil =>
      rfl
  | cons required remaining ih =>
      let predicate := fun actual : Token =>
        actual.artifact == required.artifact &&
          !(used.contains actual.id)
      have predicateStable :
          ∀ actual,
            predicate (flipRuntimeCardinality actual) = predicate actual := by
        intro actual
        simp [predicate, flipRuntimeCardinality]
      have candidateFlip :=
        find?_map_cardinality_flip predicate available predicateStable
      cases candidate : available.find? predicate with
      | none =>
          simp [matchInputs, candidate, candidateFlip]
      | some actual =>
          have candidateFlipped :
              (available.map flipRuntimeCardinality).find? predicate =
                some (flipRuntimeCardinality actual) := by
            simpa [candidate] using candidateFlip
          have kindStable :
              artifactKind? program
                (flipRuntimeCardinality actual).artifact =
              artifactKind? program actual.artifact := by
            rfl
          cases kindResult : artifactKind? program actual.artifact with
          | none =>
              simp [matchInputs, candidate, candidateFlipped,
                kindStable, kindResult]
          | some kind =>
              have recursive := ih
                (available := consumeMatched kind available actual)
                (used := actual.id :: used)
              simpa [matchInputs, candidate, candidateFlipped,
                kindStable, kindResult, consumeMatched_cardinality_flip]
                using recursive

private def flipStateCardinality (state : State) : State :=
  { state with
    available := state.available.map flipRuntimeCardinality }

/--
Function eligibility depends on artifact presence and occurrence identity,
not on whether runtime tokens are unitary or collections.
-/
theorem canExecute_ignores_cardinality_flip
    (program : Program) (state : State) (function : FunctionDefinition) :
    canExecute program state function =
      canExecute program (flipStateCardinality state) function := by
  simp [canExecute, flipStateCardinality,
    matchInputs_success_ignores_cardinality_flip]

/--
Flipping every runtime token's cardinality cannot change which inferred
continuations are selected. It can still affect collection-expansion metadata
on subsequent outputs.
-/
theorem continueFromBranch_controls_ignore_cardinality_flip
    (program : Program) (state : State) (branch : OutputBranch) :
    (continueFromBranch program (flipStateCardinality state) branch).map
        (fun configuration => configuration.control) =
      (continueFromBranch program state branch).map
        (fun configuration => configuration.control) := by
  cases next : branch.next with
  | some target =>
      rfl
  | none =>
      simp [continueFromBranch, canExecute_ignores_cardinality_flip]


/-- Change cardinality independently for each runtime occurrence identity. -/
private def reassignRuntimeCardinality
    (cardinalityForId : TokenId → Cardinality) (token : Token) : Token :=
  { token with cardinality := cardinalityForId token.id }

/-- The artifact and occurrence identity of a token, excluding cardinality. -/
private def tokenIdentity (token : Token) : TokenId × ArtifactId :=
  (token.id, token.artifact)

/-- Two tokens have the same artifact and occurrence identity. -/
private def SameTokenIdentity (left right : Token) : Prop :=
  left.id = right.id ∧ left.artifact = right.artifact

/-- Tokens already used by the current match are invisible to later inputs. -/
private def eligibleTokens (used : List TokenId) (available : List Token) :
    List Token :=
  available.filter (fun token => !(used.contains token.id))

/--
Two pools have the same ordered sequence of still-eligible occurrence
identities. Cardinality and tokens whose IDs are already used are ignored.
-/
def SameEligibleIdentitySequence
    (used : List TokenId) (left right : List Token) : Prop :=
  List.Forall₂ SameTokenIdentity
    (eligibleTokens used left) (eligibleTokens used right)

private theorem filter_erase_of_false
    {α : Type} [BEq α] [LawfulBEq α]
    (predicate : α → Bool) (values : List α) (actual : α)
    (actualFiltered : predicate actual = false) :
    (values.erase actual).filter predicate = values.filter predicate := by
  induction values with
  | nil =>
      rfl
  | cons head rest ih =>
      by_cases equal : head == actual
      · have headEqualsActual : head = actual :=
          LawfulBEq.eq_of_beq equal
        subst head
        simp [List.erase, actualFiltered]
      · by_cases included : predicate head = true
        · simp [List.erase, equal, included, ih]
        · have excluded : predicate head = false := by
            cases result : predicate head <;> simp_all
          simp [List.erase, equal, excluded, ih]

private theorem eligibleTokens_after_adding_used_id
    (used : List TokenId) (id : TokenId) (available : List Token) :
    eligibleTokens (id :: used) available =
      (eligibleTokens used available).filter
        (fun token => token.id != id) := by
  induction available with
  | nil =>
      rfl
  | cons token rest ih =>
      simp [eligibleTokens, List.contains_cons, Bool.not_or,
        Bool.and_comm, Bool.and_left_comm, Bool.and_assoc, ih]

private theorem eligibleTokens_consumeMatched
    (used : List TokenId) (actual : Token)
    (kind : ArtifactKind) (available : List Token)
    (actualUnused : used.contains actual.id = false) :
    eligibleTokens (actual.id :: used)
        (consumeMatched kind available actual) =
      (eligibleTokens used available).filter
        (fun token => token.id != actual.id) := by
  cases kind with
  | constant =>
      simpa [consumeMatched] using
        eligibleTokens_after_adding_used_id used actual.id available
  | variable =>
      have actualFiltered :
          (!(actual.id :: used).contains actual.id) = false := by
        simp
      rw [show consumeMatched .variable available actual =
        available.erase actual by simp [consumeMatched]]
      rw [filter_erase_of_false
        (fun token => !((actual.id :: used).contains token.id))
        available actual actualFiltered]
      exact eligibleTokens_after_adding_used_id used actual.id available
  | error =>
      have actualFiltered :
          (!(actual.id :: used).contains actual.id) = false := by
        simp
      rw [show consumeMatched .error available actual =
        available.erase actual by simp [consumeMatched]]
      rw [filter_erase_of_false
        (fun token => !((actual.id :: used).contains token.id))
        available actual actualFiltered]
      exact eligibleTokens_after_adding_used_id used actual.id available

private theorem forall₂_filter
    {α β : Type} (relation : α → β → Prop)
    (leftPredicate : α → Bool) (rightPredicate : β → Bool)
    (predicatesAgree : ∀ left right, relation left right →
      leftPredicate left = rightPredicate right)
    {left : List α} {right : List β}
    (related : List.Forall₂ relation left right) :
    List.Forall₂ relation
      (left.filter leftPredicate) (right.filter rightPredicate) := by
  induction related with
  | nil =>
      simp
  | @cons leftHead rightHead leftTail rightTail headRelated tailRelated ih =>
      have predicatesEqual :=
        predicatesAgree leftHead rightHead headRelated
      cases leftIncluded : leftPredicate leftHead with
      | false =>
          have rightExcluded : rightPredicate rightHead = false := by
            rw [← predicatesEqual, leftIncluded]
          simpa [List.filter, leftIncluded, rightExcluded] using ih
      | true =>
          have rightIncluded : rightPredicate rightHead = true := by
            rw [← predicatesEqual, leftIncluded]
          simp [List.filter, leftIncluded, rightIncluded, headRelated, ih]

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

private theorem find?_respects_forall₂_identity
    {α β γ : Type}
    (relation : α → β → Prop)
    (leftPredicate : α → Bool) (rightPredicate : β → Bool)
    (leftValue : α → γ) (rightValue : β → γ)
    (predicatesAgree : ∀ left right, relation left right →
      leftPredicate left = rightPredicate right)
    (valuesAgree : ∀ left right, relation left right →
      leftValue left = rightValue right)
    {left : List α} {right : List β}
    (related : List.Forall₂ relation left right) :
    (left.find? leftPredicate).map leftValue =
      (right.find? rightPredicate).map rightValue := by
  induction related with
  | nil =>
      rfl
  | @cons leftHead rightHead leftTail rightTail headRelated tailRelated ih =>
      have predicatesEqual :=
        predicatesAgree leftHead rightHead headRelated
      cases leftMatches : leftPredicate leftHead with
      | false =>
          have rightDoesNotMatch : rightPredicate rightHead = false := by
            rw [← predicatesEqual, leftMatches]
          simp [List.find?, leftMatches, rightDoesNotMatch, ih]
      | true =>
          have rightMatches : rightPredicate rightHead = true := by
            rw [← predicatesEqual, leftMatches]
          simp [List.find?, leftMatches, rightMatches,
            valuesAgree leftHead rightHead headRelated]

private theorem find?_some_satisfies
    {α : Type} (predicate : α → Bool) (values : List α)
    {actual : α} (found : values.find? predicate = some actual) :
    predicate actual = true := by
  induction values with
  | nil =>
      simp at found
  | cons head tail ih =>
      cases headMatches : predicate head with
      | false =>
          exact ih (by simpa [List.find?, headMatches] using found)
      | true =>
          simp [List.find?, headMatches] at found
          cases found
          exact headMatches

private theorem matchInputs_success_respects_eligible_identity
    (program : Program) (requirements : List Token)
    (left right : List Token) (used : List TokenId)
    (same : SameEligibleIdentitySequence used left right) :
    (matchInputs program requirements left used).isSome =
      (matchInputs program requirements right used).isSome := by
  induction requirements generalizing left right used with
  | nil =>
      rfl
  | cons required remaining ih =>
      let artifactMatches := fun token : Token =>
        token.artifact == required.artifact
      let notPreviouslyUsed := fun token : Token =>
        !(used.contains token.id)
      let candidateMatches := fun token : Token =>
        artifactMatches token && notPreviouslyUsed token
      have candidateIdentity :
          (left.find? candidateMatches).map tokenIdentity =
            (right.find? candidateMatches).map tokenIdentity := by
        rw [show candidateMatches =
          (fun token => artifactMatches token && notPreviouslyUsed token) by rfl]
        rw [find?_and_filter left artifactMatches notPreviouslyUsed]
        rw [find?_and_filter right artifactMatches notPreviouslyUsed]
        exact find?_respects_forall₂_identity
          SameTokenIdentity artifactMatches artifactMatches
          tokenIdentity tokenIdentity
          (by
            intro leftToken rightToken identity
            exact congrArg (fun artifact => artifact == required.artifact)
              identity.2)
          (by
            intro leftToken rightToken identity
            exact Prod.ext identity.1 identity.2)
          same
      cases leftCandidate : left.find? candidateMatches with
      | none =>
          cases rightCandidate : right.find? candidateMatches with
          | none =>
              simp [matchInputs, leftCandidate, rightCandidate]
          | some rightActual =>
              simp [leftCandidate, rightCandidate, tokenIdentity] at
                candidateIdentity
      | some leftActual =>
          cases rightCandidate : right.find? candidateMatches with
          | none =>
              simp [leftCandidate, rightCandidate, tokenIdentity] at
                candidateIdentity
          | some rightActual =>
              have identitiesEqual :
                  tokenIdentity leftActual = tokenIdentity rightActual := by
                simpa [leftCandidate, rightCandidate] using candidateIdentity
              have identityFields := Prod.mk.inj identitiesEqual
              rcases identityFields with ⟨idsEqual, artifactsEqual⟩
              have leftCandidateMatches :
                  candidateMatches leftActual = true :=
                find?_some_satisfies candidateMatches left leftCandidate
              have rightCandidateMatches :
                  candidateMatches rightActual = true :=
                find?_some_satisfies candidateMatches right rightCandidate
              have leftUnused :
                  used.contains leftActual.id = false := by
                have selected :=
                  (Bool.and_eq_true.mp leftCandidateMatches).2
                cases result : used.contains leftActual.id <;>
                  simp_all
              have rightUnused :
                  used.contains rightActual.id = false := by
                simpa [idsEqual] using leftUnused
              have artifactKindEqual :
                  artifactKind? program leftActual.artifact =
                    artifactKind? program rightActual.artifact := by
                rw [artifactsEqual]
              cases leftKind :
                  artifactKind? program leftActual.artifact with
              | none =>
                  have rightKind :
                      artifactKind? program rightActual.artifact = none := by
                    simpa [artifactKindEqual] using leftKind
                  simp [matchInputs, leftCandidate, rightCandidate,
                    leftKind, rightKind]
              | some kind =>
                  have rightKind :
                      artifactKind? program rightActual.artifact = some kind := by
                    simpa [artifactKindEqual] using leftKind
                  have eligibleAfterLeft :=
                    eligibleTokens_consumeMatched used leftActual kind
                      left leftUnused
                  have eligibleAfterRight :=
                    eligibleTokens_consumeMatched used rightActual kind
                      right rightUnused
                  have filteredSame :
                      List.Forall₂ SameTokenIdentity
                        ((eligibleTokens used left).filter
                          (fun token => token.id != leftActual.id))
                        ((eligibleTokens used right).filter
                          (fun token => token.id != rightActual.id)) :=
                    forall₂_filter SameTokenIdentity
                      (fun token => token.id != leftActual.id)
                      (fun token => token.id != rightActual.id)
                      (by
                        intro leftToken rightToken identity
                        simp [identity.1, idsEqual])
                      same
                  have recursiveSame :
                      SameEligibleIdentitySequence
                        (leftActual.id :: used)
                        (consumeMatched kind left leftActual)
                        (consumeMatched kind right rightActual) := by
                    unfold SameEligibleIdentitySequence
                    rw [eligibleAfterLeft, eligibleAfterRight]
                    exact filteredSame
                  have recursive :=
                    ih
                      (left := consumeMatched kind left leftActual)
                      (right := consumeMatched kind right rightActual)
                      (used := leftActual.id :: used)
                      recursiveSame
                  simp [matchInputs, leftCandidate, rightCandidate,
                    leftKind, rightKind, recursive]

/--
Changing runtime cardinalities independently by occurrence ID cannot change
whether an input contract matches. This theorem does not require globally
unique occurrence IDs: after an occurrence is selected, all remaining tokens
with that ID are excluded by the match-local used-ID set, so the exact
cardinality-dependent position erased from a pool cannot affect later matches.
-/
theorem matchInputs_success_ignores_cardinality_assignment
    (program : Program) (requirements : List Token)
    (available : List Token) (used : List TokenId)
    (cardinalityForId : TokenId → Cardinality) :
    (matchInputs program requirements available used).isSome =
      (matchInputs program requirements
        (available.map (reassignRuntimeCardinality cardinalityForId)) used).isSome := by
  have sameEligible :
      SameEligibleIdentitySequence used available
        (available.map (reassignRuntimeCardinality cardinalityForId)) := by
    induction available with
    | nil =>
        simp [SameEligibleIdentitySequence, eligibleTokens]
    | cons token rest ih =>
        by_cases unused : used.contains token.id = false
        · simp [SameEligibleIdentitySequence, eligibleTokens,
            unused, reassignRuntimeCardinality, tokenIdentity,
            SameTokenIdentity, ih]
        · have alreadyUsed : used.contains token.id = true := by
            cases result : used.contains token.id <;> simp_all
          simp [SameEligibleIdentitySequence, eligibleTokens,
            alreadyUsed, reassignRuntimeCardinality, tokenIdentity,
            SameTokenIdentity, ih]
  exact matchInputs_success_respects_eligible_identity
    program requirements available
    (available.map (reassignRuntimeCardinality cardinalityForId))
    used sameEligible


private def reassignStateCardinality
    (cardinalityForId : TokenId → Cardinality) (state : State) : State :=
  { state with
    available := state.available.map
      (reassignRuntimeCardinality cardinalityForId) }

/--
Function eligibility depends on artifact identity and distinct occurrence
availability, not on runtime cardinality. Unlike the earlier global-flip
theorem, this permits every occurrence ID to be assigned either cardinality
independently.
-/
theorem canExecute_ignores_cardinality_assignment
    (program : Program) (state : State) (function : FunctionDefinition)
    (cardinalityForId : TokenId → Cardinality) :
    canExecute program state function =
      canExecute program
        (reassignStateCardinality cardinalityForId state) function := by
  simp [canExecute, reassignStateCardinality,
    matchInputs_success_ignores_cardinality_assignment]

/--
The inferred and explicit control targets selected by a branch are invariant
under arbitrary runtime-cardinality reassignment. Cardinality may still alter
the expansion flag and output cardinalities, but does not choose continuations.
-/
theorem continueFromBranch_controls_ignore_cardinality_assignment
    (program : Program) (state : State) (branch : OutputBranch)
    (cardinalityForId : TokenId → Cardinality) :
    (continueFromBranch program
        (reassignStateCardinality cardinalityForId state) branch).map
        (fun configuration => configuration.control) =
      (continueFromBranch program state branch).map
        (fun configuration => configuration.control) := by
  cases next : branch.next with
  | some target =>
      rfl
  | none =>
      simp [continueFromBranch, next,
        canExecute_ignores_cardinality_assignment]

end Tect.Universality
