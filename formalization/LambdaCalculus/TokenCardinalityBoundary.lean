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
def SameTokenIdentity (left right : Token) : Prop :=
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


/-- Equality of ordered token identities, excluding cardinality. -/
def SameTokenIdentitySequence (left right : List Token) : Prop :=
  List.Forall₂ SameTokenIdentity left right

/--
Observational relation for matcher results. It preserves success/failure,
the residual occurrence/artifact sequence, and the IDs of matched constants.
It intentionally ignores expansion metadata and token cardinalities.
-/
def MatchOutcomeIdentityEquivalent
    (left right : Option (List Token × Bool × List TokenId)) : Prop :=
  match left, right with
  | none, none => True
  | some leftResult, some rightResult =>
      SameTokenIdentitySequence leftResult.1.1 rightResult.1.1 ∧
        leftResult.2 = rightResult.2
  | _, _ => False

private theorem erase_preserves_identity_sequence_after_find
    {left right : List Token}
    (same : List.Forall₂ SameTokenIdentity left right)
    (leftPredicate rightPredicate : Token → Bool)
    (predicatesAgree : ∀ leftToken rightToken,
      SameTokenIdentity leftToken rightToken →
        leftPredicate leftToken = rightPredicate rightToken)
    (leftPredicateRespectsIdentity : ∀ first second,
      SameTokenIdentity first second →
        leftPredicate first = leftPredicate second)
    (rightPredicateRespectsIdentity : ∀ first second,
      SameTokenIdentity first second →
        rightPredicate first = rightPredicate second)
    (actualLeft actualRight : Token)
    (leftFound : left.find? leftPredicate = some actualLeft)
    (rightFound : right.find? rightPredicate = some actualRight) :
    List.Forall₂ SameTokenIdentity
      (left.erase actualLeft) (right.erase actualRight) := by
  induction same generalizing actualLeft actualRight with
  | nil =>
      simp at leftFound
  | @cons leftHead rightHead leftTail rightTail headRelated tailRelated ih =>
      have headPredicatesAgree :=
        predicatesAgree leftHead rightHead headRelated
      cases leftMatches : leftPredicate leftHead with
      | false =>
          have rightDoesNotMatch :
              rightPredicate rightHead = false := by
            rw [← headPredicatesAgree]
            exact leftMatches
          have leftTailFound :
              leftTail.find? leftPredicate = some actualLeft := by
            simpa [List.find?, leftMatches] using leftFound
          have rightTailFound :
              rightTail.find? rightPredicate = some actualRight := by
            simpa [List.find?, rightDoesNotMatch] using rightFound
          have leftHeadUnequal :
              (leftHead == actualLeft) = false := by
            cases comparison : (leftHead == actualLeft) with
            | false =>
                rfl
            | true =>
                have equality : leftHead = actualLeft :=
                  LawfulBEq.eq_of_beq comparison
                have identity : SameTokenIdentity leftHead actualLeft :=
                  ⟨congrArg Token.id equality,
                    congrArg Token.artifact equality⟩
                have predicatesEqual :=
                  leftPredicateRespectsIdentity leftHead actualLeft identity
                have actualMatches :=
                  find?_some_satisfies leftPredicate
                    (leftHead :: leftTail) leftFound
                have headMatches : leftPredicate leftHead = true := by
                  rw [predicatesEqual]
                  exact actualMatches
                simp [leftMatches] at headMatches
          have rightHeadUnequal :
              (rightHead == actualRight) = false := by
            cases comparison : (rightHead == actualRight) with
            | false =>
                rfl
            | true =>
                have equality : rightHead = actualRight :=
                  LawfulBEq.eq_of_beq comparison
                have identity : SameTokenIdentity rightHead actualRight :=
                  ⟨congrArg Token.id equality,
                    congrArg Token.artifact equality⟩
                have predicatesEqual :=
                  rightPredicateRespectsIdentity rightHead actualRight identity
                have actualMatches :=
                  find?_some_satisfies rightPredicate
                    (rightHead :: rightTail) rightFound
                have headMatches : rightPredicate rightHead = true := by
                  rw [predicatesEqual]
                  exact actualMatches
                simp [rightDoesNotMatch] at headMatches
          have tailsRelated :=
            ih leftTailFound rightTailFound
          simpa [List.erase, leftHeadUnequal, rightHeadUnequal] using
            List.Forall₂.cons headRelated tailsRelated
      | true =>
          have rightMatches : rightPredicate rightHead = true := by
            rw [← headPredicatesAgree]
            exact leftMatches
          have leftSelected :
              leftHead = actualLeft := by
            simpa [List.find?, leftMatches] using leftFound
          have rightSelected :
              rightHead = actualRight := by
            simpa [List.find?, rightMatches] using rightFound
          subst actualLeft
          subst actualRight
          simpa [List.erase] using tailRelated

private theorem matchInputs_preserves_identity_outcome
    (program : Program) (requirements : List Token)
    (left right : List Token) (used : List TokenId)
    (same : SameTokenIdentitySequence left right) :
    MatchOutcomeIdentityEquivalent
      (matchInputs program requirements left used)
      (matchInputs program requirements right used) := by
  induction requirements generalizing left right used with
  | nil =>
      simp [matchInputs, MatchOutcomeIdentityEquivalent,
        SameTokenIdentitySequence]
  | cons required remaining ih =>
      let predicate := fun actual : Token =>
        actual.artifact == required.artifact &&
          !(used.contains actual.id)
      have candidateIdentity :
          (left.find? predicate).map tokenIdentity =
            (right.find? predicate).map tokenIdentity :=
        find?_respects_forall₂_identity
          SameTokenIdentity predicate predicate tokenIdentity tokenIdentity
          (by
            intro leftToken rightToken identity
            simp [predicate, identity.1, identity.2])
          (by
            intro leftToken rightToken identity
            exact Prod.ext identity.1 identity.2)
          same
      cases leftCandidate : left.find? predicate with
      | none =>
          cases rightCandidate : right.find? predicate with
          | none =>
              simp [matchInputs, predicate, leftCandidate, rightCandidate,
                MatchOutcomeIdentityEquivalent]
          | some rightActual =>
              simp [leftCandidate, rightCandidate, tokenIdentity] at
                candidateIdentity
      | some leftActual =>
          cases rightCandidate : right.find? predicate with
          | none =>
              simp [leftCandidate, rightCandidate, tokenIdentity] at
                candidateIdentity
          | some rightActual =>
              have identitiesEqual :
                  tokenIdentity leftActual = tokenIdentity rightActual := by
                simpa [leftCandidate, rightCandidate] using candidateIdentity
              have idsEqual : leftActual.id = rightActual.id :=
                congrArg Prod.fst identitiesEqual
              have artifactsEqual : leftActual.artifact = rightActual.artifact :=
                congrArg Prod.snd identitiesEqual
              have predicatesAgree :
                  ∀ leftToken rightToken,
                    SameTokenIdentity leftToken rightToken →
                      predicate leftToken = predicate rightToken := by
                intro leftToken rightToken identity
                simp [predicate, identity.1, identity.2]
              have predicateRespectsIdentity :
                  ∀ first second, SameTokenIdentity first second →
                    predicate first = predicate second := by
                intro first second identity
                simp [predicate, identity.1, identity.2]
              have kindEqual :
                  artifactKind? program leftActual.artifact =
                    artifactKind? program rightActual.artifact := by
                rw [artifactsEqual]
              cases leftKind :
                  artifactKind? program leftActual.artifact with
              | none =>
                  have rightKind :
                      artifactKind? program rightActual.artifact = none := by
                    simpa [kindEqual] using leftKind
                  simp [matchInputs, predicate, leftCandidate, rightCandidate,
                    leftKind, rightKind, MatchOutcomeIdentityEquivalent]
              | some kind =>
                  have rightKind :
                      artifactKind? program rightActual.artifact = some kind := by
                    simpa [kindEqual] using leftKind
                  have consumedSame :
                      SameTokenIdentitySequence
                        (consumeMatched kind left leftActual)
                        (consumeMatched kind right rightActual) := by
                    cases kind with
                    | constant =>
                        simpa [consumeMatched, SameTokenIdentitySequence] using same
                    | variable =>
                        simpa [consumeMatched, SameTokenIdentitySequence] using
                          erase_preserves_identity_sequence_after_find
                            same predicate predicate predicatesAgree
                            predicateRespectsIdentity predicateRespectsIdentity
                            leftActual rightActual leftCandidate rightCandidate
                    | error =>
                        simpa [consumeMatched, SameTokenIdentitySequence] using
                          erase_preserves_identity_sequence_after_find
                            same predicate predicate predicatesAgree
                            predicateRespectsIdentity predicateRespectsIdentity
                            leftActual rightActual leftCandidate rightCandidate
                  have recursive :=
                    ih
                      (left := consumeMatched kind left leftActual)
                      (right := consumeMatched kind right rightActual)
                      (used := leftActual.id :: used)
                      consumedSame
                  have recursiveWithRightId :
                      MatchOutcomeIdentityEquivalent
                        (matchInputs program remaining
                          (consumeMatched kind left leftActual)
                          (leftActual.id :: used))
                        (matchInputs program remaining
                          (consumeMatched kind right rightActual)
                          (rightActual.id :: used)) := by
                    simpa [idsEqual] using recursive
                  simp [matchInputs, predicate, leftCandidate, rightCandidate,
                    leftKind, rightKind, MatchOutcomeIdentityEquivalent,
                    recursiveWithRightId]

private theorem sameTokenIdentitySequence_reassignCardinality
    (cardinalityForId : TokenId → Cardinality)
    (available : List Token) :
    SameTokenIdentitySequence available
      (available.map (reassignRuntimeCardinality cardinalityForId)) := by
  induction available with
  | nil =>
      simp [SameTokenIdentitySequence]
  | cons token rest ih =>
      simp only [List.map_cons, SameTokenIdentitySequence]
      exact List.Forall₂.cons
        ⟨rfl, rfl⟩ ih

/--
Cardinality reassignment preserves the full matcher outcome modulo
cardinality and expansion metadata: success/failure, residual occurrence and
artifact order, and matched constant occurrence IDs are all unchanged.
-/
theorem matchInputs_cardinality_assignment_preserves_identity_outcome
    (program : Program) (requirements : List Token)
    (available : List Token) (used : List TokenId)
    (cardinalityForId : TokenId → Cardinality) :
    MatchOutcomeIdentityEquivalent
      (matchInputs program requirements available used)
      (matchInputs program requirements
        (available.map (reassignRuntimeCardinality cardinalityForId)) used) :=
  matchInputs_preserves_identity_outcome
    program requirements available
    (available.map (reassignRuntimeCardinality cardinalityForId)) used
    (sameTokenIdentitySequence_reassignCardinality
      cardinalityForId available)


/-- Two execution states agree on all non-cardinality runtime identity data. -/
def SameExecutionIdentityState (left right : State) : Prop :=
  left.usedConstants = right.usedConstants ∧
    left.nextTokenId = right.nextTokenId ∧
    SameTokenIdentitySequence left.available right.available

/-- Related branch successors retain their branch and execution identity state. -/
def SameBranchSuccessorIdentity
    (left right : List (State × OutputBranch)) : Prop :=
  List.Forall₂
    (fun leftSuccessor rightSuccessor =>
      leftSuccessor.2 = rightSuccessor.2 ∧
        SameExecutionIdentityState leftSuccessor.1 rightSuccessor.1)
    left right

/-- Optional function executions agree modulo cardinality metadata. -/
def SameOptionalBranchSuccessorIdentity
    (left right : Option (List (State × OutputBranch))) : Prop :=
  match left, right with
  | none, none => True
  | some leftSuccessors, some rightSuccessors =>
      SameBranchSuccessorIdentity leftSuccessors rightSuccessors
  | _, _ => False

private theorem sameTokenIdentitySequence_append
    {leftPrefix rightPrefix leftSuffix rightSuffix : List Token}
    (prefixSame : SameTokenIdentitySequence leftPrefix rightPrefix)
    (suffixSame : SameTokenIdentitySequence leftSuffix rightSuffix) :
    SameTokenIdentitySequence
      (leftPrefix ++ leftSuffix) (rightPrefix ++ rightSuffix) := by
  induction prefixSame with
  | nil =>
      simpa [SameTokenIdentitySequence] using suffixSame
  | cons head tail inductionHypothesis =>
      simp only [List.cons_append, SameTokenIdentitySequence]
      exact List.Forall₂.cons head (inductionHypothesis suffixSame)

private theorem adjustedFreshOutputs_identity
    (leftNextId rightNextId : TokenId)
    (nextIdsEqual : leftNextId = rightNextId)
    (leftExpanded rightExpanded : Bool)
    (outputs : List Token) :
    SameTokenIdentitySequence
      (adjustedOutputs leftExpanded (freshenOutputs leftNextId outputs))
      (adjustedOutputs rightExpanded (freshenOutputs rightNextId outputs)) := by
  subst rightNextId
  induction outputs generalizing leftNextId with
  | nil =>
      simp [SameTokenIdentitySequence]
  | cons output rest inductionHypothesis =>
      simp [SameTokenIdentitySequence, SameTokenIdentity,
        adjustedOutputs, freshenOutputs, inductionHypothesis]

private theorem produce_preserves_identity_state
    (left right : State)
    (same : SameExecutionIdentityState left right)
    (leftExpanded rightExpanded : Bool) (outputs : List Token) :
    SameExecutionIdentityState
      (produce left leftExpanded outputs)
      (produce right rightExpanded outputs) := by
  rcases same with ⟨usedEqual, nextEqual, availableEqual⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [produce, usedEqual]
  · simp [produce, nextEqual]
  · apply sameTokenIdentitySequence_append
    · exact availableEqual
    · exact adjustedFreshOutputs_identity
        left.nextTokenId right.nextTokenId nextEqual
        leftExpanded rightExpanded outputs

private theorem branchSuccessors_preserve_identity_state
    {left right : State}
    (same : SameExecutionIdentityState left right)
    (leftExpanded rightExpanded : Bool)
    (branches : List OutputBranch) :
    SameBranchSuccessorIdentity
      (branchSuccessors left leftExpanded branches)
      (branchSuccessors right rightExpanded branches) := by
  induction branches with
  | nil =>
      simp [SameBranchSuccessorIdentity, branchSuccessors]
  | cons branch rest inductionHypothesis =>
      simp only [branchSuccessors, List.map_cons]
      constructor
      · exact ⟨rfl, produce_preserves_identity_state
          left right same leftExpanded rightExpanded branch.outputs⟩
      · exact inductionHypothesis

/--
Executing a function preserves the non-cardinality identity state. The two
runs may have different expansion flags and cardinalities on produced tokens,
but they retain the same branch sequence, occurrence/artifact sequence,
constant-use IDs, and fresh-ID cursor.
-/
theorem executeFunction_preserves_identity_state
    (program : Program) (left right : State)
    (function : FunctionDefinition)
    (same : SameExecutionIdentityState left right) :
    SameOptionalBranchSuccessorIdentity
      (executeFunction program left function)
      (executeFunction program right function) := by
  have matchingEquivalent :=
    matchInputs_preserves_identity_outcome
      program function.consumes left.available right.available []
      same.2.2
  cases leftMatch :
      matchInputs program function.consumes left.available [] with
  | none =>
      cases rightMatch :
          matchInputs program function.consumes right.available [] with
      | none =>
          simp [executeFunction, leftMatch, rightMatch,
            SameOptionalBranchSuccessorIdentity]
      | some rightResult =>
          simp [leftMatch, rightMatch,
            MatchOutcomeIdentityEquivalent] at matchingEquivalent
  | some leftResult =>
      cases rightMatch :
          matchInputs program function.consumes right.available [] with
      | none =>
          simp [leftMatch, rightMatch,
            MatchOutcomeIdentityEquivalent] at matchingEquivalent
      | some rightResult =>
          have resultsEquivalent :
              SameTokenIdentitySequence leftResult.1.1 rightResult.1.1 ∧
                leftResult.2 = rightResult.2 := by
            simpa [leftMatch, rightMatch,
              MatchOutcomeIdentityEquivalent] using matchingEquivalent
          let leftNextState : State :=
            { available := leftResult.1.1
              usedConstants := leftResult.2 ++ left.usedConstants
              nextTokenId := left.nextTokenId }
          let rightNextState : State :=
            { available := rightResult.1.1
              usedConstants := rightResult.2 ++ right.usedConstants
              nextTokenId := right.nextTokenId }
          have nextStatesEquivalent :
              SameExecutionIdentityState leftNextState rightNextState := by
            rcases resultsEquivalent with
              ⟨availableEqual, constantsEqual⟩
            refine ⟨?_, ?_, ?_⟩
            · simp [leftNextState, rightNextState,
                constantsEqual, same.1]
            · simp [leftNextState, rightNextState, same.2.1]
            · simpa [leftNextState, rightNextState] using availableEqual
          let outputBranches :=
            if function.produces.isEmpty then
              [{ outputs := [], next := none }]
            else
              function.produces
          have successorsEquivalent :=
            branchSuccessors_preserve_identity_state
              nextStatesEquivalent leftResult.1.2 rightResult.1.2
              outputBranches
          simpa [executeFunction, leftMatch, rightMatch,
            leftNextState, rightNextState, outputBranches,
            SameOptionalBranchSuccessorIdentity] using successorsEquivalent


/-- Configurations agree on control and on non-cardinality runtime identity. -/
def SameConfigurationIdentity
    (left right : Configuration) : Prop :=
  left.control = right.control ∧
    SameExecutionIdentityState left.state right.state

private theorem canExecute_respects_identity_sequence
    (program : Program) (left right : State)
    (function : FunctionDefinition)
    (same : SameTokenIdentitySequence left.available right.available) :
    canExecute program left function = canExecute program right function := by
  have eligibleSame :
      SameEligibleIdentitySequence [] left.available right.available := by
    simpa [SameEligibleIdentitySequence, eligibleTokens] using same
  exact matchInputs_success_respects_eligible_identity
    program function.consumes left.available right.available [] eligibleSame

private theorem readyConfigurations_sameIdentity
    (functions : List FunctionDefinition)
    (left right : State)
    (same : SameExecutionIdentityState left right) :
    List.Forall₂ SameConfigurationIdentity
      (functions.map fun function =>
        ({ control := ControlState.ready function.id, state := left } : Configuration))
      (functions.map fun function =>
        ({ control := ControlState.ready function.id, state := right } : Configuration)) := by
  induction functions with
  | nil =>
      simp
  | cons function rest inductionHypothesis =>
      simp only [List.map_cons]
      exact List.Forall₂.cons ⟨rfl, same⟩ inductionHypothesis

private theorem continueFromBranch_preserves_configuration_identity
    (program : Program) (left right : State) (branch : OutputBranch)
    (same : SameExecutionIdentityState left right) :
    List.Forall₂ SameConfigurationIdentity
      (continueFromBranch program left branch)
      (continueFromBranch program right branch) := by
  cases next : branch.next with
  | some target =>
      simp [continueFromBranch, next, SameConfigurationIdentity]
      exact ⟨rfl, same⟩
  | none =>
      let leftDestinations := program.functions.filter (fun candidate =>
        hasDataDependency branch candidate &&
          canExecute program left candidate)
      let rightDestinations := program.functions.filter (fun candidate =>
        hasDataDependency branch candidate &&
          canExecute program right candidate)
      have destinationsEqual : leftDestinations = rightDestinations := by
        dsimp [leftDestinations, rightDestinations]
        apply List.filter_congr
        intro candidate _
        rw [canExecute_respects_identity_sequence
          program left right candidate same.2.2]
      by_cases empty : leftDestinations.isEmpty
      · have rightEmpty : rightDestinations.isEmpty := by
          simpa [destinationsEqual] using empty
        simp [continueFromBranch, next, leftDestinations,
          rightDestinations, empty, rightEmpty, SameConfigurationIdentity]
        exact ⟨rfl, same⟩
      · have rightNonempty : ¬ rightDestinations.isEmpty := by
          simpa [destinationsEqual] using empty
        simpa [continueFromBranch, next, leftDestinations,
          rightDestinations, empty, rightNonempty] using
            readyConfigurations_sameIdentity
              leftDestinations left right same

private theorem forall₂_append
    {α β : Type} (relation : α → β → Prop)
    {leftFirst leftSecond : List α}
    {rightFirst rightSecond : List β}
    (first : List.Forall₂ relation leftFirst rightFirst)
    (second : List.Forall₂ relation leftSecond rightSecond) :
    List.Forall₂ relation (leftFirst ++ leftSecond)
      (rightFirst ++ rightSecond) := by
  induction first with
  | nil =>
      simpa using second
  | cons head tail inductionHypothesis =>
      simp only [List.cons_append]
      exact List.Forall₂.cons head (inductionHypothesis second)

private theorem forall₂_flatMap
    {α β γ δ : Type}
    (relation : α → β → Prop)
    (resultRelation : γ → δ → Prop)
    (leftMap : α → List γ) (rightMap : β → List δ)
    (preserves : ∀ left right, relation left right →
      List.Forall₂ resultRelation (leftMap left) (rightMap right))
    {left : List α} {right : List β}
    (related : List.Forall₂ relation left right) :
    List.Forall₂ resultRelation
      (left.flatMap leftMap) (right.flatMap rightMap) := by
  induction related with
  | nil =>
      simp
  | cons head tail inductionHypothesis =>
      simp only [List.flatMap_cons]
      exact forall₂_append resultRelation
        (preserves _ _ head) inductionHypothesis

/--
A complete graph transition preserves control and the complete ordered
occurrence/artifact sequence, together with constant-use IDs and the fresh-ID
cursor. Cardinality and expansion metadata may differ, but that difference
cannot alter the reachable control configurations at the next step.
-/
theorem stepConfiguration_preserves_identity_state
    (program : Program) (left right : Configuration)
    (same : SameConfigurationIdentity left right) :
    List.Forall₂ SameConfigurationIdentity
      (stepConfiguration program left)
      (stepConfiguration program right) := by
  rcases same with ⟨controlEqual, stateEqual⟩
  cases left with
  | mk leftControl leftState =>
      cases right with
      | mk rightControl rightState =>
          dsimp [SameConfigurationIdentity] at controlEqual
          subst rightControl
          cases leftControl with
          | completed =>
              simp [stepConfiguration, SameConfigurationIdentity,
                stateEqual]
          | blocked functionId =>
              simp [stepConfiguration, SameConfigurationIdentity,
                stateEqual]
          | ready functionId =>
              cases functionLookup : program.findFunction functionId with
              | none =>
                  simp [stepConfiguration, functionLookup,
                    SameConfigurationIdentity, stateEqual]
              | some function =>
                  have executionsEquivalent :=
                    executeFunction_preserves_identity_state
                      program leftState rightState function stateEqual
                  cases leftExecution :
                      executeFunction program leftState function with
                  | none =>
                      cases rightExecution :
                          executeFunction program rightState function with
                      | none =>
                          simp [stepConfiguration, functionLookup,
                            leftExecution, rightExecution,
                            SameConfigurationIdentity, stateEqual]
                      | some rightSuccessors =>
                          simp [leftExecution, rightExecution,
                            SameOptionalBranchSuccessorIdentity] at
                              executionsEquivalent
                  | some leftSuccessors =>
                      cases rightExecution :
                          executeFunction program rightState function with
                      | none =>
                          simp [leftExecution, rightExecution,
                            SameOptionalBranchSuccessorIdentity] at
                              executionsEquivalent
                      | some rightSuccessors =>
                          have successorsEquivalent :
                              SameBranchSuccessorIdentity
                                leftSuccessors rightSuccessors := by
                            simpa [leftExecution, rightExecution,
                              SameOptionalBranchSuccessorIdentity]
                              using executionsEquivalent
                          have continuationsEquivalent :
                              List.Forall₂ SameConfigurationIdentity
                                (leftSuccessors.flatMap
                                  (fun successor =>
                                    continueFromBranch program
                                      successor.1 successor.2))
                                (rightSuccessors.flatMap
                                  (fun successor =>
                                    continueFromBranch program
                                      successor.1 successor.2)) :=
                            forall₂_flatMap
                              (fun leftSuccessor rightSuccessor =>
                                leftSuccessor.2 = rightSuccessor.2 ∧
                                  SameExecutionIdentityState
                                    leftSuccessor.1 rightSuccessor.1)
                              SameConfigurationIdentity
                              (fun successor =>
                                continueFromBranch program
                                  successor.1 successor.2)
                              (fun successor =>
                                continueFromBranch program
                                  successor.1 successor.2)
                              (by
                                intro leftSuccessor rightSuccessor related
                                rcases related with
                                  ⟨branchesEqual, statesEquivalent⟩
                                cases branchesEqual
                                exact continueFromBranch_preserves_configuration_identity
                                  program leftSuccessor.1 rightSuccessor.1
                                    leftSuccessor.2 statesEquivalent)
                              successorsEquivalent
                          simpa [stepConfiguration, functionLookup,
                            leftExecution, rightExecution]
                            using continuationsEquivalent


private theorem stepMany_preserves_identity_frontier
    (program : Program) {left right : List Configuration}
    (same : List.Forall₂ SameConfigurationIdentity left right) :
    List.Forall₂ SameConfigurationIdentity
      (stepMany program left) (stepMany program right) :=
  forall₂_flatMap
    SameConfigurationIdentity SameConfigurationIdentity
    (stepConfiguration program) (stepConfiguration program)
    (by
      intro leftConfiguration rightConfiguration related
      exact stepConfiguration_preserves_identity_state
        program leftConfiguration rightConfiguration related)
    same

/--
Finite-fuel graph execution preserves the identity-state relation for every
frontier path. Thus changing only cardinality metadata cannot alter the
control frontier or the ordered occurrence/artifact identities at any fixed
execution depth.
-/
theorem runFuel_preserves_identity_frontier
    (program : Program) (fuel : Nat)
    (left right : List Configuration)
    (same : List.Forall₂ SameConfigurationIdentity left right) :
    List.Forall₂ SameConfigurationIdentity
      (runFuel program fuel left) (runFuel program fuel right) := by
  induction fuel generalizing left right with
  | zero =>
      simpa [runFuel] using same
  | succ fuel inductionHypothesis =>
      simp only [runFuel]
      exact inductionHypothesis
        (stepMany program left) (stepMany program right)
        (stepMany_preserves_identity_frontier program same)

end Tect.Universality
