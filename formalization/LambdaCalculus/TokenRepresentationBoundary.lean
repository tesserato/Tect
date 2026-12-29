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

/-- Relabel one runtime occurrence without changing its artifact or cardinality. -/
private def renameRuntimeTokenId
    (rename : TokenId → TokenId) (token : Token) : Token :=
  { token with id := rename token.id }

/-- A bijective-on-its-image renaming preserves membership in a renamed ID list. -/
private theorem mem_map_rename_iff
    (rename : TokenId → TokenId)
    (injective : Function.Injective rename)
    (ids : List TokenId) (target : TokenId) :
    rename target ∈ ids.map rename ↔ target ∈ ids := by
  constructor
  · intro member
    rcases List.mem_map.mp member with ⟨source, sourceMember, mappedEq⟩
    have sourceEq : source = target := injective mappedEq
    simpa [sourceEq] using sourceMember
  · intro member
    exact List.mem_map.mpr ⟨target, member, rfl⟩

private theorem contains_map_rename
    (rename : TokenId → TokenId)
    (injective : Function.Injective rename)
    (ids : List TokenId) (target : TokenId) :
    (ids.map rename).contains (rename target) = ids.contains target := by
  simp only [List.contains_eq_mem]
  exact congrArg decide (propext
    (mem_map_rename_iff rename injective ids target))

/-- A lawful Boolean equality test is the decision procedure for equality. -/
private theorem beq_eq_decide
    {α : Type} [BEq α] [LawfulBEq α] (left right : α) :
    (left == right) = decide (left = right) := by
  by_cases equality : left = right
  · subst right
    simp
  · have unequal : (left == right) = false := by
      cases comparison : (left == right) with
      | false => rfl
      | true =>
          exact False.elim
            (equality (LawfulBEq.eq_of_beq comparison))
    simp [equality, unequal]

private theorem token_eq_rename_iff
    (rename : TokenId → TokenId)
    (injective : Function.Injective rename)
    (left right : Token) :
    renameRuntimeTokenId rename left =
      renameRuntimeTokenId rename right ↔ left = right := by
  constructor
  · intro equality
    cases left with
    | mk leftId leftArtifact leftCardinality =>
      cases right with
      | mk rightId rightArtifact rightCardinality =>
        have fields :
            rename leftId = rename rightId ∧
              leftArtifact = rightArtifact ∧
              leftCardinality = rightCardinality := by
          simpa [renameRuntimeTokenId] using equality
        rcases fields with ⟨idEquality, artifactEquality, cardinalityEquality⟩
        have idEquality := injective idEquality
        cases idEquality
        cases artifactEquality
        cases cardinalityEquality
        rfl
  · intro equality
    cases equality
    rfl

private theorem token_beq_rename
    (rename : TokenId → TokenId)
    (injective : Function.Injective rename)
    (left right : Token) :
    (renameRuntimeTokenId rename left ==
      renameRuntimeTokenId rename right) = (left == right) := by
  rw [beq_eq_decide, beq_eq_decide]
  exact congrArg decide
    (propext (token_eq_rename_iff rename injective left right))

private theorem erase_map_rename
    (rename : TokenId → TokenId)
    (injective : Function.Injective rename)
    (tokens : List Token) (actual : Token) :
    (tokens.map (renameRuntimeTokenId rename)).erase
        (renameRuntimeTokenId rename actual) =
      (tokens.erase actual).map (renameRuntimeTokenId rename) := by
  induction tokens with
  | nil =>
      rfl
  | cons token rest ih =>
      simp [List.erase, token_beq_rename rename injective, ih]

private theorem consumeMatched_rename
    (rename : TokenId → TokenId)
    (injective : Function.Injective rename)
    (kind : ArtifactKind) (available : List Token) (actual : Token) :
    consumeMatched kind
        (available.map (renameRuntimeTokenId rename))
        (renameRuntimeTokenId rename actual) =
      (consumeMatched kind available actual).map
        (renameRuntimeTokenId rename) := by
  cases kind <;>
    simp [consumeMatched, erase_map_rename rename injective]

private theorem candidate_rename
    (rename : TokenId → TokenId)
    (injective : Function.Injective rename)
    (required : Token) (used : List TokenId) (actual : Token) :
    (renameRuntimeTokenId rename actual).artifact == required.artifact &&
      !((used.map rename).contains
        (renameRuntimeTokenId rename actual).id) =
    (actual.artifact == required.artifact &&
      !(used.contains actual.id)) := by
  simp [renameRuntimeTokenId, contains_map_rename rename injective]

private theorem findCandidate_rename
    (rename : TokenId → TokenId)
    (injective : Function.Injective rename)
    (required : Token) (used : List TokenId) (available : List Token) :
    (available.map (renameRuntimeTokenId rename)).find?
        (fun actual =>
          actual.artifact == required.artifact &&
            !((used.map rename).contains actual.id)) =
      (available.find?
        (fun actual =>
          actual.artifact == required.artifact &&
            !(used.contains actual.id))).map
              (renameRuntimeTokenId rename) := by
  induction available with
  | nil =>
      rfl
  | cons actual rest ih =>
      simp [List.find?, candidate_rename rename injective, ih]

private def renameMatchResult (rename : TokenId → TokenId)
    (result : List Token × Bool × List TokenId) :
    List Token × Bool × List TokenId :=
  (result.1.1.map (renameRuntimeTokenId rename),
    result.1.2, result.2.map rename)

/--
The input matcher is equivariant under any injective relabelling of runtime
occurrence IDs, provided the same relabelling is applied to the available
pool and the per-match used-ID set. The residual pool and constant-use result
are relabelled correspondingly.

This is specifically a theorem about `matchInputs`. It does not claim that
the complete execution relation is invariant under arbitrary numeric
renamings: fresh output allocation uses the numeric maximum and successor.
-/
theorem matchInputs_runtime_id_renaming_equivariant
    (program : Program) (requirements : List Token)
    (available : List Token) (used : List TokenId)
    (rename : TokenId → TokenId)
    (injective : Function.Injective rename) :
    matchInputs program requirements
        (available.map (renameRuntimeTokenId rename))
        (used.map rename) =
      (matchInputs program requirements available used).map
        (renameMatchResult rename) := by
  induction requirements generalizing available used with
  | nil =>
      rfl
  | cons required remaining ih =>
      simp [matchInputs, findCandidate_rename, consumeMatched_rename,
        ih, renameMatchResult]


/-- Shift all runtime occurrence IDs by one fixed nonnegative offset. -/
private def shiftRuntimeTokenId (offset : TokenId) (token : Token) : Token :=
  { token with id := offset + token.id }

/-- Shift the token identities and the fresh-ID cursor together. -/
private def shiftRuntimeState (offset : TokenId) (state : State) : State :=
  { state with
    available := state.available.map (shiftRuntimeTokenId offset)
    usedConstants := state.usedConstants.map (fun id => offset + id)
    nextTokenId := offset + state.nextTokenId }

/-- Apply the same runtime-state shift to a graph configuration. -/
private def shiftConfiguration (offset : TokenId)
    (configuration : Configuration) : Configuration :=
  { configuration with state := shiftRuntimeState offset configuration.state }

private theorem shiftTokenId_injective (offset : TokenId) :
    Function.Injective (fun id : TokenId => offset + id) := by
  intro left right equality
  exact Nat.add_left_cancel equality

/--
Fresh output allocation commutes with a uniform additive shift of its ID
cursor. The order and non-ID fields of the output list are preserved.
-/
private theorem freshenOutputs_shift
    (offset nextId : TokenId) (outputs : List Token) :
    freshenOutputs (offset + nextId) outputs =
      (freshenOutputs nextId outputs).map
        (shiftRuntimeTokenId offset) := by
  induction outputs generalizing nextId with
  | nil =>
      rfl
  | cons token rest ih =>
      simp [freshenOutputs, shiftRuntimeTokenId, ih, Nat.add_assoc]

private theorem adjustedOutputs_shift
    (offset : TokenId) (expanded : Bool) (outputs : List Token) :
    adjustedOutputs expanded
        (outputs.map (shiftRuntimeTokenId offset)) =
      (adjustedOutputs expanded outputs).map
        (shiftRuntimeTokenId offset) := by
  simp [adjustedOutputs, shiftRuntimeTokenId]

/-- Producing a branch's outputs commutes with the runtime-state shift. -/
private theorem produce_shift
    (offset : TokenId) (state : State) (expanded : Bool)
    (outputs : List Token) :
    shiftRuntimeState offset (produce state expanded outputs) =
      produce (shiftRuntimeState offset state) expanded outputs := by
  cases state with
  | mk available usedConstants nextTokenId =>
      simp [produce, shiftRuntimeState, freshenOutputs_shift,
        adjustedOutputs_shift, List.map_append, Nat.add_assoc]

/-- Every branch successor is preserved under the same runtime-state shift. -/
private theorem branchSuccessors_shift
    (offset : TokenId) (state : State) (expanded : Bool)
    (branches : List OutputBranch) :
    branchSuccessors (shiftRuntimeState offset state) expanded branches =
      (branchSuccessors state expanded branches).map
        (fun (nextState, branch) =>
          (shiftRuntimeState offset nextState, branch)) := by
  simp [branchSuccessors, produce_shift]

/-- Input-contract eligibility is independent of an additive shift of IDs. -/
private theorem canExecute_shift
    (offset : TokenId) (program : Program) (state : State)
    (function : FunctionDefinition) :
    canExecute program (shiftRuntimeState offset state) function =
      canExecute program state function := by
  have matching :=
    matchInputs_runtime_id_renaming_equivariant
      program function.consumes state.available []
      (fun id => offset + id) (shiftTokenId_injective offset)
  simpa [canExecute, shiftRuntimeState, shiftRuntimeTokenId,
    renameRuntimeTokenId, renameMatchResult] using
      congrArg Option.isSome matching

/-- Continuation selection is unchanged when only runtime IDs are shifted. -/
private theorem continueFromBranch_shift
    (offset : TokenId) (program : Program) (state : State)
    (branch : OutputBranch) :
    continueFromBranch program (shiftRuntimeState offset state) branch =
      (continueFromBranch program state branch).map
        (shiftConfiguration offset) := by
  cases next : branch.next with
  | some target =>
      simp [continueFromBranch, shiftConfiguration, shiftRuntimeState]
  | none =>
      simp [continueFromBranch, shiftConfiguration, canExecute_shift]

/--
Executing one function and selecting its output branches commutes with a
uniform additive shift of all runtime occurrence IDs and the fresh-ID cursor.
-/
private theorem executeFunction_shift
    (offset : TokenId) (program : Program) (state : State)
    (function : FunctionDefinition) :
    executeFunction program (shiftRuntimeState offset state) function =
      (executeFunction program state function).map
        (fun successors =>
          successors.map (fun (nextState, branch) =>
            (shiftRuntimeState offset nextState, branch))) := by
  cases state with
  | mk available usedConstants nextTokenId =>
      have matching :=
        matchInputs_runtime_id_renaming_equivariant
          program function.consumes available []
          (fun id => offset + id) (shiftTokenId_injective offset)
      simp [executeFunction, shiftRuntimeState, shiftRuntimeTokenId,
        renameRuntimeTokenId, renameMatchResult, matching,
        branchSuccessors_shift, List.map_append, Nat.add_assoc]

/--
A complete graph transition is equivariant under uniform additive shifts of
runtime occurrence IDs, provided the state's fresh-ID cursor is shifted too.
This is stronger than matcher-only invariance, but intentionally weaker than
invariance under arbitrary injective renamings: fresh output allocation uses
successor arithmetic.
-/
theorem stepConfiguration_additive_id_shift_equivariant
    (offset : TokenId) (program : Program)
    (configuration : Configuration) :
    stepConfiguration program (shiftConfiguration offset configuration) =
      (stepConfiguration program configuration).map
        (shiftConfiguration offset) := by
  cases configuration with
  | mk control state =>
      cases control with
      | completed =>
          rfl
      | blocked functionId =>
          rfl
      | ready functionId =>
          simp [stepConfiguration, shiftConfiguration,
            executeFunction_shift, continueFromBranch_shift]

/-- A token equality test is false when its artifact IDs differ. -/
private theorem token_beq_false_of_artifact_ne
    {left right : Token}
    (different : left.artifact ≠ right.artifact) :
    (left == right) = false := by
  cases equality : (left == right) with
  | false =>
      rfl
  | true =>
      have tokenEquality : left = right :=
        LawfulBEq.eq_of_beq equality
      exact False.elim
        (different (congrArg Token.artifact tokenEquality))

/-- Erasing a different-artifact occurrence leaves a prepended token intact. -/
private theorem erase_prepend_unmatched
    (extra : Token) (available : List Token) (actual : Token)
    (different : extra.artifact ≠ actual.artifact) :
    (extra :: available).erase actual = extra :: available.erase actual := by
  simp [List.erase,
    token_beq_false_of_artifact_ne (left := extra) (right := actual) different]

/-- An unrelated prepended occurrence survives a successful match unchanged. -/
private theorem consumeMatched_prepend_unmatched
    (kind : ArtifactKind) (extra : Token)
    (available : List Token) (actual : Token)
    (different : extra.artifact ≠ actual.artifact) :
    consumeMatched kind (extra :: available) actual =
      extra :: consumeMatched kind available actual := by
  cases kind with
  | constant =>
      rfl
  | variable =>
      simp [consumeMatched, erase_prepend_unmatched extra available actual different]
  | error =>
      simp [consumeMatched, erase_prepend_unmatched extra available actual different]

/-- If `find?` succeeds, the returned element satisfies its predicate. -/
private theorem find?_some_satisfies_predicate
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

/--
Prepending a token whose artifact is absent from the entire input contract
cannot affect matching. The token remains at the front of the residual pool;
all other matcher results are unchanged. This generalizes the single-input
eligibility theorem to contracts with any number of requirements.
-/
theorem matchInputs_ignores_unrelated_prepended_artifact
    (program : Program) (requirements : List Token)
    (available : List Token) (used : List TokenId)
    (extra : Token)
    (irrelevant : ∀ required ∈ requirements,
      extra.artifact ≠ required.artifact) :
    matchInputs program requirements (extra :: available) used =
      (matchInputs program requirements available used).map
        (fun result =>
          (extra :: result.1.1, result.1.2, result.2)) := by
  induction requirements generalizing available used with
  | nil =>
      rfl
  | cons required remaining ih =>
      have extraDifferent : extra.artifact ≠ required.artifact :=
        irrelevant required (by simp)
      have extraDoesNotMatch :
          (extra.artifact == required.artifact) = false :=
        (token_beq_false_of_artifact_ne extraDifferent)
      let predicate := fun actual : Token =>
        actual.artifact == required.artifact &&
          !(used.contains actual.id)
      have candidateUnchanged :
          (extra :: available).find? predicate =
            available.find? predicate := by
        simp [List.find?, predicate, extraDoesNotMatch]
      cases candidate : available.find? predicate with
      | none =>
          simp [matchInputs, candidateUnchanged, candidate]
      | some actual =>
          have foundPredicate :
              predicate actual = true :=
            find?_some_satisfies_predicate predicate available candidate
          have artifactMatches :
              (actual.artifact == required.artifact) = true :=
            (Bool.and_eq_true.mp foundPredicate).1
          have artifactEquality : actual.artifact = required.artifact :=
            LawfulBEq.eq_of_beq artifactMatches
          have extraNotActual :
              extra.artifact ≠ actual.artifact := by
            intro equality
            exact extraDifferent (equality.trans artifactEquality)
          cases kindResult : artifactKind? program actual.artifact with
          | none =>
              simp [matchInputs, candidateUnchanged, candidate, kindResult]
          | some kind =>
              have consume :=
                consumeMatched_prepend_unmatched kind extra available actual
                  extraNotActual
              have tailIrrelevant :
                  ∀ next ∈ remaining,
                    extra.artifact ≠ next.artifact := by
                intro next member
                exact irrelevant next (by simp [member])
              have recursive :=
                ih (available := consumeMatched kind available actual)
                  (used := actual.id :: used) tailIrrelevant
              simp [matchInputs, candidateUnchanged, candidate, kindResult,
                consume, recursive]


/-- The first unused occurrence of the required artifact in a token pool. -/
private def firstMatchingOccurrence
    (required : Token) (used : List TokenId)
    (available : List Token) : Option Token :=
  available.find? (fun actual =>
    actual.artifact == required.artifact &&
      !(used.contains actual.id))

/--
Selecting the first matching occurrence is equivalent to first projecting
the pool onto the required artifact and then selecting the first unused ID.
Tokens of every other artifact are skipped.
-/
theorem firstMatchingOccurrence_uses_only_artifact_projection
    (required : Token) (used : List TokenId)
    (available : List Token) :
    firstMatchingOccurrence required used available =
      (available.filter
        (fun actual => actual.artifact == required.artifact)).find?
          (fun actual => !(used.contains actual.id)) := by
  induction available with
  | nil =>
      rfl
  | cons actual rest ih =>
      by_cases artifactMatches :
          actual.artifact == required.artifact
      · by_cases alreadyUsed : used.contains actual.id
        · simp [firstMatchingOccurrence, artifactMatches, alreadyUsed,
            List.find?, ih]
        · simp [firstMatchingOccurrence, artifactMatches, alreadyUsed]
      · simp [firstMatchingOccurrence, artifactMatches, ih]

/--
If two pools have the same ordered subsequence for the required artifact,
they select the same occurrence even when unrelated artifacts are
interleaved differently.
-/
theorem firstMatchingOccurrence_interleaving_invariant
    (required : Token) (used : List TokenId)
    (left right : List Token)
    (sameArtifactProjection :
      left.filter (fun actual => actual.artifact == required.artifact) =
        right.filter
          (fun actual => actual.artifact == required.artifact)) :
    firstMatchingOccurrence required used left =
      firstMatchingOccurrence required used right := by
  rw [firstMatchingOccurrence_uses_only_artifact_projection,
    firstMatchingOccurrence_uses_only_artifact_projection,
    sameArtifactProjection]


/--
Two pools have the same artifact projections when, for every artifact ID,
they contain the same ordered sequence of tokens of that artifact. Their
interleaving across different artifacts may differ.
-/
def SameArtifactProjection (left right : List Token) : Prop :=
  ∀ artifact,
    left.filter (fun token => token.artifact == artifact) =
      right.filter (fun token => token.artifact == artifact)

/-- Removing the same occurrence from projected-equal pools preserves projections. -/
private theorem sameArtifactProjection_erase
    {left right : List Token} (same : SameArtifactProjection left right)
    (actual : Token) :
    SameArtifactProjection (left.erase actual) (right.erase actual) := by
  intro artifact
  by_cases belongs : actual.artifact == artifact
  · have leftErase :
        (left.erase actual).filter
            (fun token => token.artifact == artifact) =
          (left.filter (fun token => token.artifact == artifact)).erase actual := by
      induction left with
      | nil =>
          rfl
      | cons head tail ih =>
          by_cases equal : head == actual
          · have headEqual : head = actual :=
              LawfulBEq.eq_of_beq equal
            subst head
            simp [List.erase, belongs]
          · by_cases included : head.artifact == artifact
            · simp [List.erase, equal, included, ih]
            · simp [List.erase, equal, included, ih]
    have rightErase :
        (right.erase actual).filter
            (fun token => token.artifact == artifact) =
          (right.filter (fun token => token.artifact == artifact)).erase actual := by
      induction right with
      | nil =>
          rfl
      | cons head tail ih =>
          by_cases equal : head == actual
          · have headEqual : head = actual :=
              LawfulBEq.eq_of_beq equal
            subst head
            simp [List.erase, belongs]
          · by_cases included : head.artifact == artifact
            · simp [List.erase, equal, included, ih]
            · simp [List.erase, equal, included, ih]
    rw [leftErase, rightErase, same artifact]
  · have leftErase :
        (left.erase actual).filter
            (fun token => token.artifact == artifact) =
          left.filter (fun token => token.artifact == artifact) := by
      induction left with
      | nil =>
          rfl
      | cons head tail ih =>
          by_cases equal : head == actual
          · have headEqual : head = actual :=
              LawfulBEq.eq_of_beq equal
            subst head
            simp [List.erase, belongs]
          · by_cases included : head.artifact == artifact
            · simp [List.erase, equal, included, ih]
            · simp [List.erase, equal, included, ih]
    have rightErase :
        (right.erase actual).filter
            (fun token => token.artifact == artifact) =
          right.filter (fun token => token.artifact == artifact) := by
      induction right with
      | nil =>
          rfl
      | cons head tail ih =>
          by_cases equal : head == actual
          · have headEqual : head = actual :=
              LawfulBEq.eq_of_beq equal
            subst head
            simp [List.erase, belongs]
          · by_cases included : head.artifact == artifact
            · simp [List.erase, equal, included, ih]
            · simp [List.erase, equal, included, ih]
    rw [leftErase, rightErase, same artifact]

/-- Matching effects preserve equality of all per-artifact projections. -/
private theorem sameArtifactProjection_consumeMatched
    {left right : List Token} (same : SameArtifactProjection left right)
    (kind : ArtifactKind) (actual : Token) :
    SameArtifactProjection
      (consumeMatched kind left actual)
      (consumeMatched kind right actual) := by
  cases kind with
  | constant =>
      exact same
  | variable =>
      exact sameArtifactProjection_erase same actual
  | error =>
      exact sameArtifactProjection_erase same actual

/--
Observational equivalence of matcher results: success/failure agrees, the
expansion flag and constant occurrence IDs agree, and residual pools have
the same per-artifact ordered projections.
-/
def MatchOutcomeEquivalent
    (left right : Option (List Token × Bool × List TokenId)) : Prop :=
  match left, right with
  | none, none => True
  | some leftResult, some rightResult =>
      leftResult.1.2 = rightResult.1.2 ∧
      leftResult.2 = rightResult.2 ∧
      SameArtifactProjection leftResult.1.1 rightResult.1.1
  | _, _ => False

/--
The complete input matcher depends on the ordered subsequence of each
required artifact, not on how different artifact types are interleaved.
This compares all observable matcher effects, including residual-pool
projections, expansion, and constant-use identities.
-/
theorem matchInputs_artifact_interleaving_invariant
    (program : Program) (requirements : List Token)
    (left right : List Token) (used : List TokenId)
    (same : SameArtifactProjection left right) :
    MatchOutcomeEquivalent
      (matchInputs program requirements left used)
      (matchInputs program requirements right used) := by
  induction requirements generalizing left right used with
  | nil =>
      simp [MatchOutcomeEquivalent, matchInputs, SameArtifactProjection]
  | cons required remaining ih =>
      have candidateEqual :
          firstMatchingOccurrence required used left =
            firstMatchingOccurrence required used right :=
        firstMatchingOccurrence_interleaving_invariant
          required used left right (same required.artifact)
      have candidateLeft :
          left.find? (fun actual =>
            actual.artifact == required.artifact &&
              !(used.contains actual.id)) =
            firstMatchingOccurrence required used left := by
        rfl
      have candidateRight :
          right.find? (fun actual =>
            actual.artifact == required.artifact &&
              !(used.contains actual.id)) =
            firstMatchingOccurrence required used right := by
        rfl
      rw [candidateLeft, candidateRight, candidateEqual]
      cases candidate : firstMatchingOccurrence required used left with
      | none =>
          simp [MatchOutcomeEquivalent, matchInputs, candidate]
      | some actual =>
          cases kindResult : artifactKind? program actual.artifact with
          | none =>
              simp [MatchOutcomeEquivalent, matchInputs, candidate, kindResult]
          | some kind =>
              have remainingSame :
                  SameArtifactProjection
                    (consumeMatched kind left actual)
                    (consumeMatched kind right actual) :=
                sameArtifactProjection_consumeMatched same kind actual
              have recursive := ih
                (left := consumeMatched kind left actual)
                (right := consumeMatched kind right actual)
                (used := actual.id :: used)
                remainingSame
              simp [MatchOutcomeEquivalent, matchInputs, candidate,
                kindResult, recursive]


/--
Matcher outcome equivalence necessarily preserves success versus failure.
The other fields of a successful result may be compared separately.
-/
private theorem matchOutcomeEquivalent_isSome_eq
    {left right : Option (List Token × Bool × List TokenId)}
    (equivalent : MatchOutcomeEquivalent left right) :
    left.isSome = right.isSome := by
  cases left <;> cases right <;>
    simp [MatchOutcomeEquivalent] at equivalent ⊢

/--
Function eligibility is invariant under cross-artifact interleaving when
the ordered subsequence of every artifact is preserved. This lifts the
matcher theorem to the predicate used by inferred continuation selection.
-/
theorem canExecute_artifact_interleaving_invariant
    (program : Program) (left right : State)
    (function : FunctionDefinition)
    (same : SameArtifactProjection left.available right.available) :
    canExecute program left function =
      canExecute program right function := by
  unfold canExecute
  exact matchOutcomeEquivalent_isSome_eq
    (matchInputs_artifact_interleaving_invariant
      program function.consumes left.available right.available [] same)

/--
The control targets selected by an output branch are invariant under
cross-artifact interleaving. Explicit targets are trivially unaffected;
inferred targets depend on eligibility, which is determined by the
per-artifact ordered subsequences.
-/
theorem continueFromBranch_controls_artifact_interleaving_invariant
    (program : Program) (left right : State) (branch : OutputBranch)
    (same : SameArtifactProjection left.available right.available) :
    (continueFromBranch program left branch).map
        (fun configuration => configuration.control) =
      (continueFromBranch program right branch).map
        (fun configuration => configuration.control) := by
  cases next : branch.next with
  | some target =>
      rfl
  | none =>
      have eligibility :
          ∀ candidate ∈ program.functions,
            canExecute program left candidate =
              canExecute program right candidate := by
        intro candidate _
        exact canExecute_artifact_interleaving_invariant
          program left right candidate same
      simp [continueFromBranch, next, eligibility]


/--
Two execution states have the same control-relevant pool projection when
their fresh-ID cursors agree and each artifact has the same ordered token
subsequence. The global interleaving and accumulated constant-use metadata
are deliberately excluded.
-/
def SameExecutionProjection (left right : State) : Prop :=
  left.nextTokenId = right.nextTokenId ∧
    SameArtifactProjection left.available right.available

/-- Pairwise projection equivalence for corresponding output-branch states. -/
def SameBranchSuccessorProjection
    (left right : List (State × OutputBranch)) : Prop :=
  List.Forall₂
    (fun leftSuccessor rightSuccessor =>
      leftSuccessor.2 = rightSuccessor.2 ∧
        SameExecutionProjection leftSuccessor.1 rightSuccessor.1)
    left right

/-- Optional branch-successor results agree on success and corresponding projections. -/
def SameOptionalBranchSuccessorProjection
    (left right : Option (List (State × OutputBranch))) : Prop :=
  match left, right with
  | none, none => True
  | some leftSuccessors, some rightSuccessors =>
      SameBranchSuccessorProjection leftSuccessors rightSuccessors
  | _, _ => False

private theorem produce_preserves_execution_projection
    {left right : State}
    (same : SameExecutionProjection left right)
    (expanded : Bool) (outputs : List Token) :
    SameExecutionProjection
      (produce left expanded outputs)
      (produce right expanded outputs) := by
  rcases same with ⟨nextEqual, availableEqual⟩
  cases left with
  | mk leftAvailable leftUsed leftNext =>
    cases right with
    | mk rightAvailable rightUsed rightNext =>
      dsimp at nextEqual
      subst rightNext
      constructor
      · rfl
      · intro artifact
        have poolsEqual := availableEqual artifact
        change
          (leftAvailable ++
            adjustedOutputs expanded (freshenOutputs leftNext outputs)).filter
              (fun token => token.artifact == artifact) =
          (rightAvailable ++
            adjustedOutputs expanded (freshenOutputs leftNext outputs)).filter
              (fun token => token.artifact == artifact)
        simp only [List.filter_append]
        rw [poolsEqual]

private theorem branchSuccessors_preserves_execution_projection
    {left right : State}
    (same : SameExecutionProjection left right)
    (expanded : Bool) (branches : List OutputBranch) :
    SameBranchSuccessorProjection
      (branchSuccessors left expanded branches)
      (branchSuccessors right expanded branches) := by
  induction branches with
  | nil =>
      simp [SameBranchSuccessorProjection, branchSuccessors]
  | cons branch rest inductionHypothesis =>
      simp only [branchSuccessors, List.map_cons]
      constructor
      · exact ⟨rfl, produce_preserves_execution_projection
          same expanded branch.outputs⟩
      · exact inductionHypothesis

/--
Executing a function preserves the per-artifact pool projection across
states that differ only by cross-artifact interleaving. The output branch
states correspond in order, and each pair retains the same fresh-ID cursor
and per-artifact ordered token subsequences.

This relation intentionally ignores `usedConstants`: the execution matcher
starts each invocation with an empty per-match used-ID set, so that accumulated
field does not affect later eligibility.
-/
theorem executeFunction_preserves_execution_projection
    (program : Program) (left right : State)
    (function : FunctionDefinition)
    (same : SameExecutionProjection left right) :
    SameOptionalBranchSuccessorProjection
      (executeFunction program left function)
      (executeFunction program right function) := by
  have matchingEquivalent :=
    matchInputs_artifact_interleaving_invariant
      program function.consumes left.available right.available [] same.2
  cases leftMatch : matchInputs program function.consumes left.available [] with
  | none =>
      cases rightMatch :
          matchInputs program function.consumes right.available [] with
      | none =>
          simp [executeFunction, leftMatch, rightMatch,
            SameOptionalBranchSuccessorProjection]
      | some rightResult =>
          have successEqual :=
            matchOutcomeEquivalent_isSome_eq matchingEquivalent
          simp [leftMatch, rightMatch] at successEqual
  | some leftResult =>
      cases rightMatch :
          matchInputs program function.consumes right.available [] with
      | none =>
          have successEqual :=
            matchOutcomeEquivalent_isSome_eq matchingEquivalent
          simp [leftMatch, rightMatch] at successEqual
      | some rightResult =>
          have fields :
              leftResult.1.2 = rightResult.1.2 ∧
                leftResult.2 = rightResult.2 ∧
                SameArtifactProjection leftResult.1.1 rightResult.1.1 := by
            simpa [leftMatch, rightMatch, MatchOutcomeEquivalent]
              using matchingEquivalent
          rcases fields with
            ⟨expansionEqual, constantsEqual, availableEqual⟩
          let leftAfterMatch : State :=
            { available := leftResult.1.1
              usedConstants := leftResult.2 ++ left.usedConstants
              nextTokenId := left.nextTokenId }
          let rightAfterMatch : State :=
            { available := rightResult.1.1
              usedConstants := rightResult.2 ++ right.usedConstants
              nextTokenId := right.nextTokenId }
          have statesEquivalent : SameExecutionProjection
              leftAfterMatch rightAfterMatch :=
            ⟨same.1, availableEqual⟩
          let outputBranches :=
            if function.produces.isEmpty then
              [{ outputs := [], next := none }]
            else
              function.produces
          have successorsEquivalent :=
            branchSuccessors_preserves_execution_projection
              statesEquivalent expansionEqual outputBranches
          simpa [executeFunction, leftMatch, rightMatch,
            leftAfterMatch, rightAfterMatch, outputBranches,
            SameOptionalBranchSuccessorProjection] using successorsEquivalent


/-- Configuration states related by the execution projection. -/
def SameConfigurationProjection
    (left right : Configuration) : Prop :=
  left.control = right.control ∧
    SameExecutionProjection left.state right.state

private theorem mapReadyConfigurations_same_projection
    (functions : List FunctionDefinition)
    (left right : State)
    (same : SameExecutionProjection left right) :
    List.Forall₂ SameConfigurationProjection
      (functions.map fun function =>
        ({ control := ControlState.ready function.id, state := left } : Configuration))
      (functions.map fun function =>
        ({ control := ControlState.ready function.id, state := right } : Configuration)) := by
  induction functions with
  | nil =>
      simp
  | cons function rest inductionHypothesis =>
      simp only [List.map_cons]
      constructor
      · exact ⟨rfl, same⟩
      · exact inductionHypothesis

/--
Continuation selection preserves the execution projection. Corresponding
successor configurations have the same control target and equivalent
per-artifact pools, even though their global token interleavings may differ.
-/
theorem continueFromBranch_preserves_configuration_projection
    (program : Program) (left right : State) (branch : OutputBranch)
    (same : SameExecutionProjection left right) :
    List.Forall₂ SameConfigurationProjection
      (continueFromBranch program left branch)
      (continueFromBranch program right branch) := by
  cases next : branch.next with
  | some target =>
      simp [continueFromBranch, next, SameConfigurationProjection,
        SameExecutionProjection, same]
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
        rw [canExecute_artifact_interleaving_invariant
          program left right candidate same.2]
      by_cases empty : leftDestinations.isEmpty
      · have rightEmpty : rightDestinations.isEmpty := by
          simpa [destinationsEqual] using empty
        simp [continueFromBranch, next, leftDestinations,
          rightDestinations, empty, rightEmpty,
          SameConfigurationProjection, SameExecutionProjection, same]
      · have rightNonempty : ¬ rightDestinations.isEmpty := by
          simpa [destinationsEqual] using empty
        simp [continueFromBranch, next, leftDestinations,
          rightDestinations, empty, rightNonempty]
        exact mapReadyConfigurations_same_projection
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
One complete abstract graph transition preserves the execution projection.
Corresponding successor configurations have equal control states and
per-artifact ordered token subsequences, as well as equal fresh-ID cursors.
The theorem deliberately quotients away global cross-artifact interleaving
and accumulated constant-use metadata.
-/
theorem stepConfiguration_preserves_configuration_projection
    (program : Program) (left right : Configuration)
    (same : SameConfigurationProjection left right) :
    List.Forall₂ SameConfigurationProjection
      (stepConfiguration program left)
      (stepConfiguration program right) := by
  cases left with
  | mk leftControl leftState =>
    cases right with
    | mk rightControl rightState =>
      dsimp [SameConfigurationProjection] at same
      rcases same with ⟨controlEqual, stateEquivalent⟩
      subst rightControl
      cases leftControl with
      | completed =>
          simp [stepConfiguration, SameConfigurationProjection,
            SameExecutionProjection, stateEquivalent]
      | blocked functionId =>
          simp [stepConfiguration, SameConfigurationProjection,
            SameExecutionProjection, stateEquivalent]
      | ready functionId =>
          cases functionLookup : program.findFunction functionId with
          | none =>
              simp [stepConfiguration, functionLookup,
                SameConfigurationProjection, SameExecutionProjection,
                stateEquivalent]
          | some function =>
              have executionsEquivalent :=
                executeFunction_preserves_execution_projection
                  program leftState rightState function stateEquivalent
              cases leftExecution :
                  executeFunction program leftState function with
              | none =>
                  cases rightExecution :
                      executeFunction program rightState function with
                  | none =>
                      simp [stepConfiguration, functionLookup,
                        leftExecution, rightExecution,
                        SameConfigurationProjection, SameExecutionProjection,
                        stateEquivalent]
                  | some rightSuccessors =>
                      simp [leftExecution, rightExecution,
                        SameOptionalBranchSuccessorProjection] at
                          executionsEquivalent
              | some leftSuccessors =>
                  cases rightExecution :
                      executeFunction program rightState function with
                  | none =>
                      simp [leftExecution, rightExecution,
                        SameOptionalBranchSuccessorProjection] at
                          executionsEquivalent
                  | some rightSuccessors =>
                      have successorRelation :
                          SameBranchSuccessorProjection
                            leftSuccessors rightSuccessors := by
                        simpa [leftExecution, rightExecution,
                          SameOptionalBranchSuccessorProjection]
                          using executionsEquivalent
                      have continuationsEquivalent :
                          List.Forall₂ SameConfigurationProjection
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
                              SameExecutionProjection
                                leftSuccessor.1 rightSuccessor.1)
                          SameConfigurationProjection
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
                            exact continueFromBranch_preserves_configuration_projection
                              program leftSuccessor.1 rightSuccessor.1
                                leftSuccessor.2 statesEquivalent)
                          successorRelation
                      simpa [stepConfiguration, functionLookup,
                        leftExecution, rightExecution]
                        using continuationsEquivalent

end Tect.Universality
