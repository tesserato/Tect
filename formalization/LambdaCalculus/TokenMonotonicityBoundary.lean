import Tect.Semantics.Execution

namespace Tect.Universality

open Tect
open Tect.Semantics

private theorem find?_append_preserves_match
    {α : Type} (predicate : α → Bool)
    (prefix suffix : List α) (actual : α)
    (found : prefix.find? predicate = some actual) :
    (prefix ++ suffix).find? predicate = some actual := by
  induction prefix with
  | nil =>
      simp at found
  | cons head tail ih =>
      by_cases matches : predicate head = true
      · have headEquals : head = actual := by
          simpa [List.find?, matches] using found
        subst actual
        simp [List.find?, matches]
      · have tailFound : tail.find? predicate = some actual := by
          simpa [List.find?, matches] using found
        simpa [List.find?, matches] using ih tailFound

private theorem find?_success_is_member
    {α : Type} (predicate : α → Bool)
    (values : List α) (actual : α)
    (found : values.find? predicate = some actual) :
    actual ∈ values := by
  induction values with
  | nil =>
      simp at found
  | cons head tail ih =>
      by_cases matches : predicate head = true
      · have headEquals : head = actual := by
          simpa [List.find?, matches] using found
        subst actual
        simp
      · have tailFound : tail.find? predicate = some actual := by
          simpa [List.find?, matches] using found
        exact List.mem_cons_of_mem _ (ih tailFound)

private theorem erase_append_preserves_suffix
    {α : Type} [BEq α] [LawfulBEq α]
    (prefix suffix : List α) (actual : α)
    (member : actual ∈ prefix) :
    (prefix ++ suffix).erase actual = prefix.erase actual ++ suffix := by
  induction prefix with
  | nil =>
      simp at member
  | cons head tail ih =>
      by_cases matches : head == actual
      · have headEquals : head = actual :=
          LawfulBEq.eq_of_beq matches
        subst head
        simp [List.erase, matches]
      · have tailMember : actual ∈ tail := by
          simp only [List.mem_cons] at member
          rcases member with headEquals | tailMember
          · subst head
            exact False.elim (matches (by rfl))
          · exact tailMember
        simp [List.erase, matches, ih tailMember]

private theorem consumeMatched_append
    (kind : ArtifactKind) (prefix suffix : List Token)
    (actual : Token) (member : actual ∈ prefix) :
    consumeMatched kind (prefix ++ suffix) actual =
      consumeMatched kind prefix actual ++ suffix := by
  cases kind with
  | constant =>
      rfl
  | variable =>
      simp [consumeMatched, erase_append_preserves_suffix
        prefix suffix actual member]
  | error =>
      simp [consumeMatched, erase_append_preserves_suffix
        prefix suffix actual member]

/- 
A successful match commutes with appending a suffix to the available pool.

The same prefix occurrences are selected, the same expansion decision and
constant-use IDs are returned, and the suffix remains untouched at the end of
the residual pool.
-/
theorem matchInputs_append_preserves_result
    (program : Program) (requirements : List Token)
    (available : List Token) (used : List TokenId)
    (additional : List Token) :
    matchInputs program requirements (available ++ additional) used =
      (matchInputs program requirements available used).map
        (fun outcome =>
          (outcome.1 ++ additional, outcome.2.1, outcome.2.2)) := by
  induction requirements generalizing available used with
  | nil =>
      simp [matchInputs]
  | cons required remaining inductionHypothesis =>
      let predicate := fun actual : Token =>
        actual.artifact == required.artifact &&
          !(used.contains actual.id)
      cases candidate : available.find? predicate with
      | none =>
          simp [matchInputs, candidate]
      | some actual =>
          cases kindResult : artifactKind? program actual.artifact with
          | none =>
              simp [matchInputs, candidate, kindResult]
          | some kind =>
              have actualMember : actual ∈ available :=
                find?_success_is_member predicate available actual candidate
              have appendedCandidate :
                  (available ++ additional).find? predicate =
                    some actual :=
                find?_append_preserves_match predicate
                  available additional actual candidate
              have appendedConsumption :
                  consumeMatched kind (available ++ additional) actual =
                    consumeMatched kind available actual ++ additional :=
                consumeMatched_append kind available additional actual
                  actualMember
              simp only [matchInputs, candidate, kindResult]
              rw [appendedCandidate, appendedConsumption]
              rw [inductionHypothesis
                (available := consumeMatched kind available actual)
                (used := actual.id :: used)]
              cases recursive :
                  matchInputs program remaining
                    (consumeMatched kind available actual)
                    (actual.id :: used) <;>
                simp [recursive, Option.map]

/--
A successful input match remains successful when any additional tokens are
appended after the existing pool. The matcher continues to select the same
first matching occurrences from the original prefix.
-/
theorem matchInputs_success_preserved_by_appending
    (program : Program) (requirements : List Token)
    (available : List Token) (used : List TokenId)
    (additional : List Token)
    (successful :
      (matchInputs program requirements available used).isSome = true) :
    (matchInputs program requirements (available ++ additional) used).isSome
      = true := by
  induction requirements generalizing available used with
  | nil =>
      simp [matchInputs]
  | cons required remaining ih =>
      let predicate := fun actual : Token =>
        actual.artifact == required.artifact &&
          !(used.contains actual.id)
      cases candidate : available.find? predicate with
      | none =>
          simp [matchInputs, candidate] at successful
      | some actual =>
          have actualMember : actual ∈ available :=
            find?_success_is_member predicate available actual candidate
          cases kindResult : artifactKind? program actual.artifact with
          | none =>
              simp [matchInputs, candidate, kindResult] at successful
          | some kind =>
              have recursiveSuccess :
                  (matchInputs program remaining
                    (consumeMatched kind available actual)
                    (actual.id :: used)).isSome = true := by
                simpa [matchInputs, candidate, kindResult] using successful
              have appendedCandidate :
                  (available ++ additional).find? predicate =
                    some actual :=
                find?_append_preserves_match predicate
                  available additional actual candidate
              have appendedConsumption :
                  consumeMatched kind (available ++ additional) actual =
                    consumeMatched kind available actual ++ additional :=
                consumeMatched_append kind available additional actual
                  actualMember
              have recursiveAppended := ih
                (available := consumeMatched kind available actual)
                (used := actual.id :: used)
                recursiveSuccess
              simpa [matchInputs, appendedCandidate, kindResult,
                appendedConsumption] using recursiveAppended

/--
Inferred continuation eligibility is monotone under appending tokens: once a
function's positive input contract is satisfiable, appending more occurrences
cannot disable it.
-/
theorem canExecute_monotone_under_appending
    (program : Program) (state : State)
    (function : FunctionDefinition) (additional : List Token)
    (eligible : canExecute program state function = true) :
    canExecute program
      { state with available := state.available ++ additional } function = true := by
  apply matchInputs_success_preserved_by_appending
    program function.consumes state.available [] additional
  simpa [canExecute] using eligible


/--
A function that is eligible in a state remains eligible after an occurrence
of any artifact is added. In particular, adding an occurrence cannot turn a
successful positive contract into a failed one.
-/
theorem canExecute_cannot_be_disabled_by_adding_artifact
    (program : Program) (state : State) (function : FunctionDefinition)
    (additional : Token)
    (eligible : canExecute program state function = true) :
    canExecute program
      { state with available := state.available ++ [additional] } function
        = true := by
  exact canExecute_monotone_under_appending
    program state function [additional] eligible

/--
A positive input contract cannot implement an exact artifact-absence guard.
When the tested artifact is absent, any successful contract remains
successful after a token of that artifact is appended; an absence guard
would instead have to become disabled.
-/
theorem canExecute_cannot_implement_artifact_absence_guard
    (program : Program) (state : State) (function : FunctionDefinition)
    (artifact : ArtifactId) (token : Token)
    (artifactAbsent : ∀ existing ∈ state.available,
      existing.artifact ≠ artifact)
    (tokenHasArtifact : token.artifact = artifact)
    (enabledWhenAbsent : canExecute program state function = true) :
    canExecute program
      { state with available := state.available ++ [token] } function
        = true := by
  exact canExecute_cannot_be_disabled_by_adding_artifact
    program state function token enabledWhenAbsent

end Tect.Universality
