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


private theorem nodup_append_of_no_overlap
    {α : Type} (left right : List α)
    (leftNodup : left.Nodup) (rightNodup : right.Nodup)
    (noOverlap : ∀ value, value ∈ left → value ∉ right) :
    (left ++ right).Nodup := by
  induction left with
  | nil =>
      simpa using rightNodup
  | cons head tail inductionHypothesis =>
      rcases leftNodup with ⟨headNotTail, tailNodup⟩
      have tailNoOverlap :
          ∀ value, value ∈ tail → value ∉ right := by
        intro value member
        exact noOverlap value (by simp [member])
      have headNotRight : head ∉ right :=
        noOverlap head (by simp)
      have headNotAppend : head ∉ tail ++ right := by
        simp only [List.mem_append]
        exact not_or.mpr ⟨headNotTail, headNotRight⟩
      apply List.nodup_cons.mpr
      exact ⟨headNotAppend,
        inductionHypothesis tailNodup tailNoOverlap⟩

private theorem adjustedFreshOutputs_id_lower_bound
    (expanded : Bool) (nextId : TokenId) (outputs : List Token) :
    ∀ token ∈ adjustedOutputs expanded (freshenOutputs nextId outputs),
      nextId ≤ token.id := by
  intro token member
  rcases List.mem_map.mp member with ⟨freshToken, freshMember, equality⟩
  have lowerBound :=
    freshenOutputs_id_lower_bound nextId outputs freshToken freshMember
  have sameId := congrArg Token.id equality
  omega

private theorem adjustedFreshOutputs_id_lt_advanced_cursor
    (expanded : Bool) (nextId : TokenId) (outputs : List Token) :
    ∀ token ∈ adjustedOutputs expanded (freshenOutputs nextId outputs),
      token.id < nextId + outputs.length := by
  intro token member
  rcases List.mem_map.mp member with ⟨freshToken, freshMember, equality⟩
  have upperBound :=
    freshenOutputs_id_lt_advanced_cursor nextId outputs freshToken freshMember
  have sameId := congrArg Token.id equality
  omega

/--
The initial runtime pool satisfies the occurrence identity invariant when
the entry contract's occurrence IDs are unique. The fresh cursor is computed
as one greater than the maximum seed ID.
-/
theorem initialConfiguration_preserves_runtime_identity_invariant
    (program : Program) (entry : FunctionDefinition)
    (entrypointResolves :
      program.findFunction program.entrypoint = some entry)
    (entryIdsUnique : RuntimeOccurrenceIdsUnique entry.consumes) :
    RuntimeIdentityInvariant (initialConfiguration program).state := by
  constructor
  · simpa [initialConfiguration, entrypointResolves,
      RuntimeOccurrenceIdsUnique] using entryIdsUnique
  · intro token member
    have fresh :=
      token_id_lt_nextTokenIdAfter entry.consumes token member
    simpa [initialConfiguration, entrypointResolves] using fresh

/--
Appending freshly allocated outputs preserves unique occurrence IDs and
cursor freshness, provided the input state already satisfies both
invariants. This is the central invariant needed to justify occurrence IDs
as distinct resources rather than arbitrary labels.
-/
theorem produce_preserves_runtime_identity_invariant
    (state : State) (expanded : Bool) (outputs : List Token)
    (invariant : RuntimeIdentityInvariant state) :
    RuntimeIdentityInvariant (produce state expanded outputs) := by
  rcases invariant with ⟨availableUnique, cursorFresh⟩
  constructor
  · change
      (state.available.map Token.id ++
        (adjustedOutputs expanded
          (freshenOutputs state.nextTokenId outputs)).map Token.id).Nodup
    apply nodup_append_of_no_overlap
    · exact availableUnique
    · rw [adjustedOutputs_preserves_ids]
      exact freshenOutputs_ids_nodup state.nextTokenId outputs
    · intro id memberAvailable memberFresh
      rcases List.mem_map.mp memberAvailable with
        ⟨availableToken, availableMember, idEqual⟩
      rcases List.mem_map.mp memberFresh with
        ⟨freshToken, freshMember, freshIdEqual⟩
      have oldUpper := cursorFresh availableToken availableMember
      have newLower := adjustedFreshOutputs_id_lower_bound
        expanded state.nextTokenId outputs freshToken freshMember
      have oldId : availableToken.id = id := idEqual.symm
      have newId : freshToken.id = id := by
        have adjustedId := congrArg Token.id freshIdEqual
        exact adjustedId.symm
      omega
  · intro token member
    change token ∈
      state.available ++
        adjustedOutputs expanded
          (freshenOutputs state.nextTokenId outputs) at member
    rcases List.mem_append.mp member with oldMember | freshMember
    · have oldUpper := cursorFresh token oldMember
      simp only [produce]
      omega
    · have freshUpper := adjustedFreshOutputs_id_lt_advanced_cursor
        expanded state.nextTokenId outputs token freshMember
      simp only [produce]
      omega

/-- Each state produced by branching preserves the runtime identity invariant. -/
theorem branchSuccessors_preserve_runtime_identity_invariant
    (state : State) (expanded : Bool) (branches : List OutputBranch)
    (invariant : RuntimeIdentityInvariant state)
    (successor : State × OutputBranch)
    (member : successor ∈ branchSuccessors state expanded branches) :
    RuntimeIdentityInvariant successor.1 := by
  rcases List.mem_map.mp member with ⟨branch, _, equality⟩
  subst successor
  exact produce_preserves_runtime_identity_invariant
    state expanded branch.outputs invariant

/-- Membership in an erased list implies membership in the original list. -/
private theorem mem_erase_imp_mem
    {α : Type} [BEq α] [LawfulBEq α]
    {value actual : α} {values : List α}
    (member : value ∈ values.erase actual) :
    value ∈ values := by
  induction values with
  | nil =>
      simp at member
  | cons head tail inductionHypothesis =>
      by_cases matches : head == actual
      · have headEquals : head = actual :=
          LawfulBEq.eq_of_beq matches
        subst head
        simp [List.erase, matches] at member ⊢
        exact List.mem_cons_of_mem _ (inductionHypothesis member)
      · simp [List.erase, matches] at member
        rcases member with headEquals | tailMember
        · simp [headEquals]
        · exact List.mem_cons_of_mem _ (inductionHypothesis tailMember)

/-- Erasing a token preserves uniqueness of occurrence IDs. -/
private theorem erase_preserves_runtime_occurrence_ids_unique
    (available : List Token) (actual : Token)
    (unique : RuntimeOccurrenceIdsUnique available) :
    RuntimeOccurrenceIdsUnique (available.erase actual) := by
  induction available with
  | nil =>
      simp [RuntimeOccurrenceIdsUnique] at unique ⊢
  | cons head tail inductionHypothesis =>
      have idsUnique := unique
      simp only [RuntimeOccurrenceIdsUnique, List.map_cons] at idsUnique ⊢
      rcases List.nodup_cons.mp idsUnique with
        ⟨headNotTail, tailUnique⟩
      by_cases matches : head == actual
      · have headEquals : head = actual :=
          LawfulBEq.eq_of_beq matches
        subst head
        simpa [List.erase, matches] using tailUnique
      · have headNotResidual :
            head.id ∉ (tail.erase actual).map Token.id := by
          intro member
          rcases List.mem_map.mp member with
            ⟨token, tokenMember, tokenIdEqual⟩
          have tokenInTail := mem_erase_imp_mem tokenMember
          have tokenIdMember :
              token.id ∈ tail.map Token.id :=
            List.mem_map.mpr ⟨token, tokenInTail, rfl⟩
          exact headNotTail (by simpa [tokenIdEqual] using tokenIdMember)
      simp only [List.erase, matches]
      exact List.nodup_cons.mpr
        ⟨headNotResidual, inductionHypothesis tailUnique⟩

/-- Erasing tokens preserves a strict upper bound on all remaining IDs. -/
private theorem erase_preserves_runtime_cursor_fresh
    (available : List Token) (actual : Token) (nextId : TokenId)
    (fresh : ∀ token ∈ available, token.id < nextId) :
    ∀ token ∈ available.erase actual, token.id < nextId := by
  intro token member
  exact fresh token (mem_erase_imp_mem member)

/-- Matching effects preserve pool identity invariants for the same cursor. -/
private theorem consumeMatched_preserves_pool_identity
    (kind : ArtifactKind) (available : List Token) (actual : Token)
    (nextId : TokenId)
    (unique : RuntimeOccurrenceIdsUnique available)
    (fresh : ∀ token ∈ available, token.id < nextId) :
    RuntimeOccurrenceIdsUnique (consumeMatched kind available actual) ∧
      (∀ token ∈ consumeMatched kind available actual,
        token.id < nextId) := by
  cases kind with
  | constant =>
      exact ⟨unique, fresh⟩
  | variable =>
      exact ⟨erase_preserves_runtime_occurrence_ids_unique
          available actual unique,
        erase_preserves_runtime_cursor_fresh
          available actual nextId fresh⟩
  | error =>
      exact ⟨erase_preserves_runtime_occurrence_ids_unique
          available actual unique,
        erase_preserves_runtime_cursor_fresh
          available actual nextId fresh⟩

/-- If find? succeeds, the selected token is present in the source pool. -/
private theorem find?_some_mem
    {α : Type} (predicate : α → Bool) (values : List α)
    {actual : α} (found : values.find? predicate = some actual) :
    actual ∈ values := by
  induction values with
  | nil =>
      simp at found
  | cons head tail inductionHypothesis =>
      by_cases matches : predicate head
      · have equal : head = actual := by
          simpa [List.find?, matches] using found
        subst actual
        simp
      · have tailFound : tail.find? predicate = some actual := by
          simpa [List.find?, matches] using found
        exact List.mem_cons_of_mem _ (inductionHypothesis tailFound)

/--
A successful input match only removes available occurrences. Under unique
runtime IDs, its residual pool still has unique occurrence identities; all
residual IDs also remain below the unchanged allocation cursor.
-/
theorem matchInputs_preserves_pool_identity_invariant
    (program : Program) (requirements : List Token)
    (available : List Token) (used : List TokenId)
    (nextId : TokenId)
    (unique : RuntimeOccurrenceIdsUnique available)
    (fresh : ∀ token ∈ available, token.id < nextId) :
    ∀ expansion constants remaining,
      matchInputs program requirements available used =
        some (remaining, expansion, constants) →
      RuntimeOccurrenceIdsUnique remaining ∧
        (∀ token ∈ remaining, token.id < nextId) := by
  induction requirements generalizing available used with
  | nil =>
      intro expansion constants remaining success
      simp [matchInputs] at success
      subst remaining
      exact ⟨unique, fresh⟩
  | cons required rest inductionHypothesis =>
      intro expansion constants remaining success
      let predicate := fun actual : Token =>
        actual.artifact == required.artifact &&
          !(used.contains actual.id)
      cases candidate : available.find? predicate with
      | none =>
          simp [matchInputs, candidate, predicate] at success
      | some actual =>
          have actualMember : actual ∈ available :=
            find?_some_mem predicate available candidate
          cases kindResult : artifactKind? program actual.artifact with
          | none =>
              simp [matchInputs, candidate, predicate, kindResult] at success
          | some kind =>
              have afterMatchInvariant :=
                consumeMatched_preserves_pool_identity
                  kind available actual nextId unique fresh
              cases recursive :
                  matchInputs program rest
                    (consumeMatched kind available actual)
                    (actual.id :: used) with
              | none =>
                  simp [matchInputs, candidate, predicate,
                    kindResult, recursive] at success
              | some (finalAvailable, laterExpansion, constantsUsed) =>
                  have recursiveInvariant :=
                    inductionHypothesis
                      (available := consumeMatched kind available actual)
                      (used := actual.id :: used)
                      afterMatchInvariant.1 afterMatchInvariant.2
                      laterExpansion constantsUsed finalAvailable rfl
                  simp [matchInputs, candidate, predicate,
                    kindResult, recursive] at success
                  subst remaining
                  exact recursiveInvariant


/--
Every branch successor produced by a successful function execution preserves
runtime identity invariants, assuming the input state's pool satisfies them.
The match may consume variables/errors, but cannot create or duplicate IDs.
-/
theorem executeFunction_preserves_runtime_identity_invariant
    (program : Program) (state : State)
    (function : FunctionDefinition)
    (invariant : RuntimeIdentityInvariant state)
    (successors : List (State × OutputBranch))
    (execution :
      executeFunction program state function = some successors) :
    ∀ successor ∈ successors,
      RuntimeIdentityInvariant successor.1 := by
  unfold executeFunction at execution
  cases matched :
      matchInputs program function.consumes state.available [] with
  | none =>
      simp [matched] at execution
  | some result =>
      rcases result with ⟨remaining, expanded, constants⟩
      have matchedInvariant :=
        matchInputs_preserves_pool_identity_invariant
          program function.consumes state.available [] state.nextTokenId
          invariant.1 invariant.2 expanded constants remaining matched
      let nextState : State :=
        { available := remaining
          usedConstants := constants ++ state.usedConstants
          nextTokenId := state.nextTokenId }
      have nextInvariant : RuntimeIdentityInvariant nextState := by
        exact ⟨matchedInvariant.1, matchedInvariant.2⟩
      have executionEquality :
          branchSuccessors nextState expanded
            (if function.produces.isEmpty then
              [{ outputs := [], next := none }]
             else
              function.produces) = successors := by
        simpa [matched, nextState] using execution
      subst successors
      intro successor member
      exact branchSuccessors_preserve_runtime_identity_invariant
        nextState expanded
        (if function.produces.isEmpty then
          [{ outputs := [], next := none }]
         else
          function.produces)
        nextInvariant successor member

/-- Continuation selection never changes the runtime state it receives. -/
private theorem continueFromBranch_preserves_state
    (program : Program) (state : State) (branch : OutputBranch)
    (configuration : Configuration)
    (member :
      configuration ∈ continueFromBranch program state branch) :
    configuration.state = state := by
  cases next : branch.next with
  | some target =>
      simp [continueFromBranch, next] at member
      simpa using member
  | none =>
      simp [continueFromBranch, next] at member
      split at member
      · simp at member
        subst configuration
        rfl
      · rcases List.mem_map.mp member with
          ⟨candidate, candidateMember, configurationEquality⟩
        cases configurationEquality
        rfl

/-- Continuation selection preserves any invariant on its input runtime state. -/
theorem continueFromBranch_preserves_runtime_identity_invariant
    (program : Program) (state : State) (branch : OutputBranch)
    (invariant : RuntimeIdentityInvariant state)
    (configuration : Configuration)
    (member :
      configuration ∈ continueFromBranch program state branch) :
    RuntimeIdentityInvariant configuration.state := by
  rw [continueFromBranch_preserves_state
    program state branch configuration member]
  exact invariant

/--
Every successor of a graph transition preserves runtime identity invariants,
provided the state initially satisfies them. Together with the initial-state
and production lemmas, this establishes the invariant for all reachable
abstract execution paths under a unique entry-token-ID assumption.
-/
theorem stepConfiguration_preserves_runtime_identity_invariant
    (program : Program) (configuration : Configuration)
    (invariant : RuntimeIdentityInvariant configuration.state)
    (successor : Configuration)
    (member :
      successor ∈ stepConfiguration program configuration) :
    RuntimeIdentityInvariant successor.state := by
  cases configuration with
  | mk control state =>
      cases control with
      | completed =>
          simpa [stepConfiguration] using invariant
      | blocked functionId =>
          simpa [stepConfiguration] using invariant
      | ready functionId =>
          cases lookup : program.findFunction functionId with
          | none =>
              simpa [stepConfiguration, lookup] using invariant
          | some function =>
              cases execution :
                  executeFunction program state function with
              | none =>
                  simpa [stepConfiguration, lookup, execution] using invariant
              | some successors =>
                  have memberExpanded :
                      successor ∈ successors.flatMap
                        (fun pair =>
                          continueFromBranch program pair.1 pair.2) := by
                    simpa [stepConfiguration, lookup, execution] using member
                  rcases List.mem_flatMap.mp memberExpanded with
                    ⟨pair, pairMember, continuationMember⟩
                  have producedInvariant :=
                    executeFunction_preserves_runtime_identity_invariant
                      program state function invariant successors execution
                      pair pairMember
                  exact continueFromBranch_preserves_runtime_identity_invariant
                    program pair.1 pair.2 producedInvariant
                    successor continuationMember


/-- One step of the whole frontier preserves the invariant on every path. -/
theorem stepMany_preserves_runtime_identity_invariant
    (program : Program) (frontier : List Configuration)
    (invariant : ∀ configuration ∈ frontier,
      RuntimeIdentityInvariant configuration.state)
    (successor : Configuration)
    (member : successor ∈ stepMany program frontier) :
    RuntimeIdentityInvariant successor.state := by
  rcases List.mem_flatMap.mp member with
    ⟨configuration, configurationMember, successorMember⟩
  exact stepConfiguration_preserves_runtime_identity_invariant
    program configuration (invariant configuration configurationMember)
    successor successorMember

/--
Bounded graph execution preserves runtime occurrence uniqueness and cursor
freshness for every path in its frontier. This theorem concerns the current
abstract graph executor, not the separate logical expansion enumerator.
-/
theorem runFuel_preserves_runtime_identity_invariant
    (program : Program) (fuel : Nat) (frontier : List Configuration)
    (invariant : ∀ configuration ∈ frontier,
      RuntimeIdentityInvariant configuration.state)
    (configuration : Configuration)
    (member : configuration ∈ runFuel program fuel frontier) :
    RuntimeIdentityInvariant configuration.state := by
  induction fuel generalizing frontier with
  | zero =>
      simpa [runFuel] using invariant configuration member
  | succ fuel inductionHypothesis =>
      apply inductionHypothesis
        (frontier := stepMany program frontier)
      · intro next nextMember
        exact stepMany_preserves_runtime_identity_invariant
          program frontier invariant next nextMember
      · simpa [runFuel] using member

/--
Every configuration reachable within a fixed fuel budget from the resolved
entry point has unique occurrence IDs and a fresh allocation cursor, provided
the entry contract's seed IDs are unique.
-/
theorem initial_runFuel_preserves_runtime_identity_invariant
    (program : Program) (entry : FunctionDefinition)
    (entrypointResolves :
      program.findFunction program.entrypoint = some entry)
    (entryIdsUnique : RuntimeOccurrenceIdsUnique entry.consumes)
    (fuel : Nat) (configuration : Configuration)
    (member :
      configuration ∈
        runFuel program fuel [initialConfiguration program]) :
    RuntimeIdentityInvariant configuration.state := by
  apply runFuel_preserves_runtime_identity_invariant
    program fuel [initialConfiguration program]
  · intro initial initialMember
    simp at initialMember
    subst initial
    exact initialConfiguration_preserves_runtime_identity_invariant
      program entry entrypointResolves entryIdsUnique
  · exact member

end Tect.Universality
