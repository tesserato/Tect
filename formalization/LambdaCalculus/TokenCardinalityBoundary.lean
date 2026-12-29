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

end Tect.Universality
