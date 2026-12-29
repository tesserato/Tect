import LambdaCalculus.ControlCapacityBoundary
import LambdaCalculus.TokenFreshnessBoundary

namespace Tect.Universality

open Tect
open Tect.Semantics

/--
The number of input occurrences of an artifact that are physically consumed
by a function. Constant artifacts are read-only; variables and errors are
removed from the pool.
-/
def artifactConsumableDemand
    (program : Program) (requirements : List Token)
    (artifact : ArtifactId) : Nat :=
  match artifactKind? program artifact with
  | some .constant => 0
  | _ => artifactDemand artifact requirements

private theorem artifactDemand_cons
    (artifact : ArtifactId) (required : Token)
    (remaining : List Token) :
    artifactDemand artifact (required :: remaining) =
      (if required.artifact == artifact then 1 else 0) +
        artifactDemand artifact remaining := by
  by_cases matches : required.artifact == artifact <;>
    simp [artifactDemand, artifactOccurrenceCount, matches]

private theorem find_some_mem
    {α : Type} (predicate : α → Bool) (values : List α)
    (actual : α) (found : values.find? predicate = some actual) :
    actual ∈ values := by
  induction values with
  | nil =>
      simp at found
  | cons head tail inductionHypothesis =>
      cases headMatches : predicate head with
      | false =>
          exact List.mem_cons_of_mem head
            (inductionHypothesis (by simpa [List.find?, headMatches] using found))
      | true =>
          have actualIsHead : actual = head := by
            simpa [List.find?, headMatches] using found
          subst actual
          simp

private theorem find_some_satisfies
    {α : Type} (predicate : α → Bool) (values : List α)
    (actual : α) (found : values.find? predicate = some actual) :
    predicate actual = true := by
  induction values with
  | nil =>
      simp at found
  | cons head tail inductionHypothesis =>
      cases headMatches : predicate head with
      | false =>
          exact inductionHypothesis
            (by simpa [List.find?, headMatches] using found)
      | true =>
          have actualIsHead : actual = head := by
            simpa [List.find?, headMatches] using found
          simpa [actualIsHead] using headMatches

private theorem filter_erase_of_false
    {α : Type} [BEq α] [LawfulBEq α]
    (predicate : α → Bool) (values : List α) (actual : α)
    (actualFiltered : predicate actual = false) :
    (values.erase actual).filter predicate = values.filter predicate := by
  induction values with
  | nil =>
      rfl
  | cons head tail inductionHypothesis =>
      by_cases equal : head == actual
      · have headEqualsActual : head = actual :=
          LawfulBEq.eq_of_beq equal
        subst head
        simp [List.erase, actualFiltered]
      · by_cases included : predicate head = true
        · simp [List.erase, equal, included, inductionHypothesis]
        · have excluded : predicate head = false := by
            cases result : predicate head <;> simp_all
          simp [List.erase, equal, excluded, inductionHypothesis]

private theorem filter_erase_of_true
    {α : Type} [BEq α] [LawfulBEq α]
    (predicate : α → Bool) (values : List α) (actual : α)
    (actualFiltered : predicate actual = true) :
    (values.erase actual).filter predicate =
      (values.filter predicate).erase actual := by
  induction values with
  | nil =>
      rfl
  | cons head tail inductionHypothesis =>
      by_cases equal : head == actual
      · have headEqualsActual : head = actual :=
          LawfulBEq.eq_of_beq equal
        subst head
        simp [List.erase, actualFiltered]
      · by_cases included : predicate head = true
        · simp [List.erase, equal, included, inductionHypothesis]
        · have excluded : predicate head = false := by
            cases result : predicate head <;> simp_all
          simp [List.erase, equal, excluded, inductionHypothesis]

private theorem list_length_erase_of_mem
    {α : Type} [BEq α] [LawfulBEq α]
    (values : List α) (actual : α) (member : actual ∈ values) :
    (values.erase actual).length = values.length - 1 := by
  induction values with
  | nil =>
      simp at member
  | cons head tail inductionHypothesis =>
      by_cases equal : head = actual
      · subst head
        simp [List.erase]
      · have actualInTail : actual ∈ tail := by
          rcases List.mem_cons.mp member with headCase | tailCase
          · exact False.elim (equal headCase.symm)
          · exact tailCase
        have tailLength := inductionHypothesis actualInTail
        have headNotEqual : (head == actual) = false := by
          simp [equal]
        simp [List.erase, headNotEqual, tailLength]
        omega

/--
Erasing one occurrence decreases exactly its artifact's supply by one. This
is a property of list erasure itself and does not require globally unique IDs.
-/
theorem artifactSupply_erase
    (artifact : ArtifactId) (available : List Token) (actual : Token)
    (actualMember : actual ∈ available) :
    artifactSupply artifact (available.erase actual) =
      artifactSupply artifact available -
        (if actual.artifact == artifact then 1 else 0) := by
  change
    ((available.erase actual).filter
      (fun token => token.artifact == artifact)).length =
    (available.filter
      (fun token => token.artifact == artifact)).length -
        (if actual.artifact == artifact then 1 else 0)
  by_cases matches : actual.artifact == artifact
  · have filteredMember :
        actual ∈ available.filter
          (fun token => token.artifact == artifact) :=
      List.mem_filter.mpr ⟨actualMember, matches⟩
    rw [filter_erase_of_true
      (fun token => token.artifact == artifact)
      available actual matches]
    rw [list_length_erase_of_mem _ _ filteredMember]
    simp [matches]
  · rw [filter_erase_of_false
      (fun token => token.artifact == artifact)
      available actual matches]
    simp [matches]

/--
The effect of matching one occurrence on artifact supply. Constant reads
preserve physical supply; variable and error matches erase one occurrence.
-/
theorem artifactSupply_consumeMatched
    (artifact : ArtifactId) (kind : ArtifactKind)
    (available : List Token) (actual : Token)
    (actualMember : actual ∈ available) :
    artifactSupply artifact (consumeMatched kind available actual) =
      artifactSupply artifact available -
        (if kind = .constant then 0
         else if actual.artifact == artifact then 1 else 0) := by
  cases kind with
  | constant =>
      simp [consumeMatched]
  | variable =>
      simpa [consumeMatched] using
        artifactSupply_erase artifact available actual actualMember
  | error =>
      simpa [consumeMatched] using
        artifactSupply_erase artifact available actual actualMember

/--
A successful multi-input match leaves precisely the original artifact
supply minus the occurrences physically consumed by the contract. The
statement is independent of selection order, occurrence IDs, and
cardinality. It applies to the actual residual pool returned by matchInputs.
-/
theorem matchInputs_residual_artifact_supply
    (program : Program) :
    ∀ (requirements available : List Token) (used : List TokenId)
      (outcome : List Token × Bool × List TokenId),
      matchInputs program requirements available used = some outcome →
      ∀ artifact,
        artifactSupply artifact outcome.1 =
          artifactSupply artifact available -
            artifactConsumableDemand program requirements artifact := by
  intro requirements
  induction requirements with
  | nil =>
      intro available used outcome matched artifact
      simp [matchInputs] at matched
      cases matched
      simp [artifactConsumableDemand, artifactDemand,
        artifactOccurrenceCount]
  | cons required remaining inductionHypothesis =>
      intro available used outcome matched artifact
      let predicate := fun actual : Token =>
        actual.artifact == required.artifact &&
          !(used.contains actual.id)
      cases candidateResult : available.find? predicate with
      | none =>
          simp [matchInputs, predicate, candidateResult] at matched
      | some actual =>
          have actualMember :=
            find_some_mem predicate available actual candidateResult
          have actualMatches : actual.artifact == required.artifact = true := by
            have predicatesTrue :=
              find_some_satisfies predicate available actual candidateResult
            simpa [predicate] using predicatesTrue.1
          have actualArtifactEquality :
              actual.artifact = required.artifact :=
            LawfulBEq.eq_of_beq actualMatches
          cases kindResult : artifactKind? program actual.artifact with
          | none =>
              simp [matchInputs, predicate, candidateResult, kindResult]
                at matched
          | some kind =>
              let remainingPool :=
                consumeMatched kind available actual
              cases recursiveResult :
                  matchInputs program remaining
                    remainingPool (actual.id :: used) with
              | none =>
                  simp [matchInputs, predicate, candidateResult,
                    kindResult, remainingPool, recursiveResult] at matched
              | some recursiveOutcome =>
                  have outerEquality :
                      (recursiveOutcome.1,
                        (required.cardinality == .unitary &&
                          actual.cardinality == .collection) ||
                          recursiveOutcome.2.1,
                        (if kind == .constant then
                          actual.id :: recursiveOutcome.2.2
                         else recursiveOutcome.2.2)) = outcome := by
                    simpa [matchInputs, predicate, candidateResult,
                      kindResult, remainingPool, recursiveResult] using matched
                  have remainingEquality :
                      recursiveOutcome.1 = outcome.1 :=
                    congrArg Prod.fst outerEquality
                  have recursiveSupply :=
                    inductionHypothesis remainingPool
                      (actual.id :: used) recursiveOutcome recursiveResult
                  have consumedSupply :
                      artifactSupply artifact remainingPool =
                        artifactSupply artifact available -
                          (if kind = .constant then 0
                           else if actual.artifact == artifact then 1 else 0) :=
                    artifactSupply_consumeMatched
                      artifact kind available actual actualMember
                  have kindForRequired :
                      artifactKind? program required.artifact = some kind := by
                    calc
                      artifactKind? program required.artifact =
                          artifactKind? program actual.artifact := by
                            rw [actualArtifactEquality]
                      _ = some kind := kindResult
                  rw [← remainingEquality]
                  calc
                    artifactSupply artifact recursiveOutcome.1 =
                        artifactSupply artifact remainingPool -
                          artifactConsumableDemand program remaining artifact :=
                      recursiveSupply artifact
                    _ =
                        (artifactSupply artifact available -
                          (if kind = .constant then 0
                           else if actual.artifact == artifact then 1 else 0)) -
                          artifactConsumableDemand program remaining artifact := by
                            rw [consumedSupply]
                    _ =
                        artifactSupply artifact available -
                          artifactConsumableDemand program
                            (required :: remaining) artifact := by
                              by_cases artifactIsRequired :
                                  required.artifact = artifact
                              · subst artifact
                                rw [actualArtifactEquality]
                                cases kind <;>
                                  simp [artifactConsumableDemand,
                                    kindForRequired, artifactDemand_cons] <;>
                                  omega
                              · have actualIsDifferent :
                                    actual.artifact ≠ artifact := by
                                  intro equality
                                  apply artifactIsRequired
                                  exact actualArtifactEquality.trans equality
                                have actualNotMatched :
                                    (actual.artifact == artifact) = false := by
                                  simp [actualIsDifferent]
                                have requiredNotMatched :
                                    (required.artifact == artifact) = false := by
                                  simp [artifactIsRequired]
                                simp [artifactConsumableDemand,
                                  artifactDemand_cons,
                                  actualNotMatched, requiredNotMatched]

private theorem artifactSupply_append
    (artifact : ArtifactId) (left right : List Token) :
    artifactSupply artifact (left ++ right) =
      artifactSupply artifact left + artifactSupply artifact right := by
  simp [artifactSupply, artifactOccurrenceCount,
    List.filter_append, List.length_append]

private theorem artifactSupply_freshenOutputs
    (artifact : ArtifactId) (nextId : TokenId) (outputs : List Token) :
    artifactSupply artifact (freshenOutputs nextId outputs) =
      artifactSupply artifact outputs := by
  induction outputs generalizing nextId with
  | nil =>
      rfl
  | cons output rest inductionHypothesis =>
      simp [freshenOutputs, artifactSupply, artifactOccurrenceCount,
        inductionHypothesis]

private theorem artifactSupply_adjustedOutputs
    (artifact : ArtifactId) (expanded : Bool) (outputs : List Token) :
    artifactSupply artifact (adjustedOutputs expanded outputs) =
      artifactSupply artifact outputs := by
  induction outputs with
  | nil =>
      rfl
  | cons output rest inductionHypothesis =>
      simp [adjustedOutputs, artifactSupply, artifactOccurrenceCount,
        inductionHypothesis]

/--
Producing a fixed output branch adds exactly its per-artifact output counts.
Occurrence-ID freshening and the expansion-cardinality flag do not affect
this count profile.
-/
theorem artifactSupply_produce
    (artifact : ArtifactId) (state : State)
    (expanded : Bool) (outputs : List Token) :
    artifactSupply artifact (produce state expanded outputs).available =
      artifactSupply artifact state.available +
        artifactSupply artifact outputs := by
  simp only [produce]
  rw [artifactSupply_append]
  rw [artifactSupply_adjustedOutputs]
  rw [artifactSupply_freshenOutputs]

private theorem forall₂_map_same
    {α β : Type} (values : List α)
    (leftMap rightMap : α → β) (relation : β → β → Prop)
    (related : ∀ value, relation (leftMap value) (rightMap value)) :
    List.Forall₂ relation (values.map leftMap) (values.map rightMap) := by
  induction values with
  | nil =>
      simp
  | cons head tail inductionHypothesis =>
      simp only [List.map_cons]
      exact List.Forall₂.cons
        (related head) (inductionHypothesis related)

/--
Successful executions of the same function, from states with equal
per-artifact input supplies, produce corresponding successors. Corresponding
successors retain the same output branch and have equal artifact supplies.

The states need not have the same token order, occurrence IDs, cardinalities,
or expansion flag.
-/
theorem executeFunction_respects_artifact_supply
    (program : Program) (left right : State)
    (function : FunctionDefinition)
    (leftInvariant : RuntimeIdentityInvariant left)
    (rightInvariant : RuntimeIdentityInvariant right)
    (sameSupply : SameArtifactSupply left.available right.available)
    (leftSuccessors rightSuccessors : List (State × OutputBranch))
    (leftExecution :
      executeFunction program left function = some leftSuccessors)
    (rightExecution :
      executeFunction program right function = some rightSuccessors) :
    List.Forall₂
      (fun leftSuccessor rightSuccessor =>
        leftSuccessor.2 = rightSuccessor.2 ∧
        SameArtifactSupply leftSuccessor.1.available
          rightSuccessor.1.available ∧
        RuntimeIdentityInvariant leftSuccessor.1 ∧
        RuntimeIdentityInvariant rightSuccessor.1)
      leftSuccessors rightSuccessors := by
  unfold executeFunction at leftExecution rightExecution
  cases leftMatch :
      matchInputs program function.consumes left.available [] with
  | none =>
      simp [leftMatch] at leftExecution
  | some leftResult =>
      rcases leftResult with ⟨leftRemaining, leftExpanded, leftConstants⟩
      have leftMatchedInvariant :=
        matchInputs_preserves_pool_identity_invariant
          program function.consumes left.available [] left.nextTokenId
          leftInvariant.1 leftInvariant.2
          leftExpanded leftConstants leftRemaining leftMatch
      let leftNextState : State :=
        { available := leftRemaining
          usedConstants := leftConstants ++ left.usedConstants
          nextTokenId := left.nextTokenId }
      have leftNextInvariant : RuntimeIdentityInvariant leftNextState :=
        ⟨leftMatchedInvariant.1, leftMatchedInvariant.2⟩
      cases rightMatch :
          matchInputs program function.consumes right.available [] with
      | none =>
          simp [rightMatch] at rightExecution
      | some rightResult =>
          rcases rightResult with
            ⟨rightRemaining, rightExpanded, rightConstants⟩
          have rightMatchedInvariant :=
            matchInputs_preserves_pool_identity_invariant
              program function.consumes right.available [] right.nextTokenId
              rightInvariant.1 rightInvariant.2
              rightExpanded rightConstants rightRemaining rightMatch
          let rightNextState : State :=
            { available := rightRemaining
              usedConstants := rightConstants ++ right.usedConstants
              nextTokenId := right.nextTokenId }
          have rightNextInvariant : RuntimeIdentityInvariant rightNextState :=
            ⟨rightMatchedInvariant.1, rightMatchedInvariant.2⟩
          let outputBranches :=
            if function.produces.isEmpty then
              [{ outputs := [], next := none }]
            else
              function.produces
          have leftBranches :
              branchSuccessors leftNextState leftExpanded outputBranches =
                leftSuccessors := by
            simpa [executeFunction, leftMatch, leftNextState,
              outputBranches] using leftExecution
          have rightBranches :
              branchSuccessors rightNextState rightExpanded outputBranches =
                rightSuccessors := by
            simpa [executeFunction, rightMatch, rightNextState,
              outputBranches] using rightExecution
          rw [← leftBranches, ← rightBranches]
          apply forall₂_map_same outputBranches
            (fun branch =>
              (produce leftNextState leftExpanded branch.outputs, branch))
            (fun branch =>
              (produce rightNextState rightExpanded branch.outputs, branch))
            (fun leftSuccessor rightSuccessor =>
              leftSuccessor.2 = rightSuccessor.2 ∧
                SameArtifactSupply leftSuccessor.1.available
                  rightSuccessor.1.available ∧
                RuntimeIdentityInvariant leftSuccessor.1 ∧
                RuntimeIdentityInvariant rightSuccessor.1)
          intro branch
          have leftOutputInvariant :
              RuntimeIdentityInvariant
                (produce leftNextState leftExpanded branch.outputs) :=
            produce_preserves_runtime_identity_invariant
              leftNextState leftExpanded branch.outputs leftNextInvariant
          have rightOutputInvariant :
              RuntimeIdentityInvariant
                (produce rightNextState rightExpanded branch.outputs) :=
            produce_preserves_runtime_identity_invariant
              rightNextState rightExpanded branch.outputs rightNextInvariant
          refine ⟨rfl, ?_, leftOutputInvariant, rightOutputInvariant⟩
          intro artifact
          rw [artifactSupply_produce, artifactSupply_produce]
          have leftResidual :=
            matchInputs_residual_artifact_supply program
              function.consumes left.available []
              (leftRemaining, leftExpanded, leftConstants)
              leftMatch artifact
          have rightResidual :=
            matchInputs_residual_artifact_supply program
              function.consumes right.available []
              (rightRemaining, rightExpanded, rightConstants)
              rightMatch artifact
          simpa [leftNextState, rightNextState,
            leftResidual, rightResidual, sameSupply artifact]

end Tect.Universality
