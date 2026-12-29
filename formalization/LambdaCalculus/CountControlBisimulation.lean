import LambdaCalculus.ExecutionCountAbstraction
import LambdaCalculus.ControlCapacityBoundary

namespace Tect.Universality

open Tect
open Tect.Semantics

/--
Two configurations have the same control and per-artifact runtime supply.
Unique occurrence IDs and a fresh allocation cursor are retained as
well-formedness invariants on both sides.
-/
def SameCountControlConfiguration
    (left right : Configuration) : Prop :=
  left.control = right.control ∧
    SameArtifactSupply left.state.available right.state.available ∧
    RuntimeIdentityInvariant left.state ∧
    RuntimeIdentityInvariant right.state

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

private theorem sameCountConfiguration_of_state_equalities
    (left right : Configuration) (leftState rightState : State)
    (controlEqual : left.control = right.control)
    (leftStateEqual : left.state = leftState)
    (rightStateEqual : right.state = rightState)
    (sameSupply : SameArtifactSupply leftState.available rightState.available)
    (leftInvariant : RuntimeIdentityInvariant leftState)
    (rightInvariant : RuntimeIdentityInvariant rightState) :
    SameCountControlConfiguration left right := by
  rcases left with ⟨leftControl, actualLeftState⟩
  rcases right with ⟨rightControl, actualRightState⟩
  change leftControl = rightControl at controlEqual
  change actualLeftState = leftState at leftStateEqual
  change actualRightState = rightState at rightStateEqual
  subst rightControl
  subst actualLeftState
  subst actualRightState
  exact ⟨rfl, sameSupply, leftInvariant, rightInvariant⟩

private theorem forall₂_of_map_eq_with_states
    (left right : List Configuration) (leftState rightState : State)
    (controlsEqual :
      left.map Configuration.control =
        right.map Configuration.control)
    (leftStatesEqual : ∀ configuration ∈ left,
      configuration.state = leftState)
    (rightStatesEqual : ∀ configuration ∈ right,
      configuration.state = rightState)
    (sameSupply : SameArtifactSupply leftState.available rightState.available)
    (leftInvariant : RuntimeIdentityInvariant leftState)
    (rightInvariant : RuntimeIdentityInvariant rightState) :
    List.Forall₂ SameCountControlConfiguration left right := by
  induction left generalizing right with
  | nil =>
      cases right <;> simp at controlsEqual ⊢
  | cons leftHead leftTail inductionHypothesis =>
      cases right with
      | nil =>
          simp at controlsEqual
      | cons rightHead rightTail =>
          simp only [List.map_cons] at controlsEqual
          rcases List.cons.inj controlsEqual with
            ⟨headEqual, tailEqual⟩
          have leftHeadState :=
            leftStatesEqual leftHead (by simp)
          have rightHeadState :=
            rightStatesEqual rightHead (by simp)
          have headRelated :=
            sameCountConfiguration_of_state_equalities
              leftHead rightHead leftState rightState
              headEqual leftHeadState rightHeadState
              sameSupply leftInvariant rightInvariant
          have leftTailStates : ∀ configuration ∈ leftTail,
              configuration.state = leftState := by
            intro configuration member
            exact leftStatesEqual configuration
              (List.mem_cons_of_mem leftHead member)
          have rightTailStates : ∀ configuration ∈ rightTail,
              configuration.state = rightState := by
            intro configuration member
            exact rightStatesEqual configuration
              (List.mem_cons_of_mem rightHead member)
          exact List.Forall₂.cons headRelated
            (inductionHypothesis rightTail tailEqual
              leftTailStates rightTailStates)

private theorem continueFromBranch_preserves_state_count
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

/--
Continuation selection preserves the count-control relation. The selected
control locations depend only on artifact supplies; continuation itself does
not mutate either runtime pool.
-/
theorem continueFromBranch_respects_count_control
    (program : Program) (left right : State)
    (branch : OutputBranch)
    (leftInvariant : RuntimeIdentityInvariant left)
    (rightInvariant : RuntimeIdentityInvariant right)
    (sameSupply : SameArtifactSupply left.available right.available) :
    List.Forall₂ SameCountControlConfiguration
      (continueFromBranch program left branch)
      (continueFromBranch program right branch) := by
  have controlsEqual :=
    continueFromBranch_controls_respect_artifact_supply
      program left right branch leftInvariant.1 rightInvariant.1
      sameSupply
  exact forall₂_of_map_eq_with_states
    (continueFromBranch program left branch)
    (continueFromBranch program right branch)
    left right controlsEqual
    (by
      intro configuration member
      exact continueFromBranch_preserves_state_count
        program left branch configuration member)
    (by
      intro configuration member
      exact continueFromBranch_preserves_state_count
        program right branch configuration member)
    sameSupply leftInvariant rightInvariant

/-- Execution succeeds exactly when the function's positive input contract matches. -/
theorem executeFunction_isSome_eq_canExecute
    (program : Program) (state : State)
    (function : FunctionDefinition) :
    (executeFunction program state function).isSome =
      canExecute program state function := by
  simp [executeFunction, canExecute]

/--
One complete graph transition preserves equality of control and per-artifact
supply, assuming both runtime pools satisfy the occurrence-identity invariant.
The proof pairs matching output branches and then pairs their continuations.
-/
theorem stepConfiguration_preserves_count_control
    (program : Program) (left right : Configuration)
    (same : SameCountControlConfiguration left right) :
    List.Forall₂ SameCountControlConfiguration
      (stepConfiguration program left)
      (stepConfiguration program right) := by
  rcases same with ⟨controlEqual, sameSupply, leftInvariant, rightInvariant⟩
  cases left with
  | mk leftControl leftState =>
      cases right with
      | mk rightControl rightState =>
          change leftControl = rightControl at controlEqual
          subst rightControl
          cases leftControl with
          | completed =>
              simp [stepConfiguration, SameCountControlConfiguration,
                sameSupply, leftInvariant, rightInvariant]
          | blocked functionId =>
              simp [stepConfiguration, SameCountControlConfiguration,
                sameSupply, leftInvariant, rightInvariant]
          | ready functionId =>
              cases lookup : program.findFunction functionId with
              | none =>
                  simp [stepConfiguration, lookup,
                    SameCountControlConfiguration, sameSupply,
                    leftInvariant, rightInvariant]
              | some function =>
                  have eligibilityEqual :=
                    canExecute_respects_artifact_supply
                      program leftState rightState function
                      leftInvariant.1 rightInvariant.1 sameSupply
                  have executionSuccessEqual :
                      (executeFunction program leftState function).isSome =
                        (executeFunction program rightState function).isSome := by
                    rw [executeFunction_isSome_eq_canExecute,
                      executeFunction_isSome_eq_canExecute]
                    exact eligibilityEqual
                  cases leftExecution :
                      executeFunction program leftState function with
                  | none =>
                      cases rightExecution :
                          executeFunction program rightState function with
                      | none =>
                          simp [stepConfiguration, lookup,
                            leftExecution, rightExecution,
                            SameCountControlConfiguration,
                            sameSupply, leftInvariant, rightInvariant]
                      | some rightSuccessors =>
                          simp [leftExecution, rightExecution] at
                            executionSuccessEqual
                  | some leftSuccessors =>
                      cases rightExecution :
                          executeFunction program rightState function with
                      | none =>
                          simp [leftExecution, rightExecution] at
                            executionSuccessEqual
                      | some rightSuccessors =>
                          have successorsRelated :=
                            executeFunction_respects_artifact_supply
                              program leftState rightState function
                              leftInvariant rightInvariant sameSupply
                              leftSuccessors rightSuccessors
                              leftExecution rightExecution
                          have continuationsRelated :=
                            forall₂_flatMap
                              (fun leftSuccessor rightSuccessor =>
                                leftSuccessor.2 = rightSuccessor.2 ∧
                                  SameArtifactSupply
                                    leftSuccessor.1.available
                                    rightSuccessor.1.available ∧
                                  RuntimeIdentityInvariant leftSuccessor.1 ∧
                                  RuntimeIdentityInvariant rightSuccessor.1)
                              SameCountControlConfiguration
                              (fun successor =>
                                continueFromBranch program
                                  successor.1 successor.2)
                              (fun successor =>
                                continueFromBranch program
                                  successor.1 successor.2)
                              (by
                                intro leftSuccessor rightSuccessor related
                                rcases related with
                                  ⟨branchesEqual, poolsEqual,
                                    leftSuccessorInvariant,
                                    rightSuccessorInvariant⟩
                                cases branchesEqual
                                exact continueFromBranch_respects_count_control
                                  program leftSuccessor.1 rightSuccessor.1
                                  rightSuccessor.2
                                  leftSuccessorInvariant
                                  rightSuccessorInvariant poolsEqual)
                              successorsRelated
                          simpa [stepConfiguration, lookup,
                            leftExecution, rightExecution] using
                              continuationsRelated

private theorem stepMany_preserves_count_control
    (program : Program) {left right : List Configuration}
    (same :
      List.Forall₂ SameCountControlConfiguration left right) :
    List.Forall₂ SameCountControlConfiguration
      (stepMany program left) (stepMany program right) :=
  forall₂_flatMap
    SameCountControlConfiguration SameCountControlConfiguration
    (stepConfiguration program) (stepConfiguration program)
    (by
      intro leftConfiguration rightConfiguration related
      exact stepConfiguration_preserves_count_control
        program leftConfiguration rightConfiguration related)
    same

/--
Finite-fuel execution preserves the count-control relation at every frontier.
Thus, from equally controlled states with the same per-artifact supplies and
valid unique runtime IDs, every finite-depth graph path has a corresponding
path with the same control and artifact-count state.

This abstraction intentionally forgets token order, concrete occurrence IDs,
cardinality/expansion metadata, and the physical identity of selected tokens.
-/
theorem runFuel_preserves_count_control_frontier
    (program : Program) (fuel : Nat)
    (left right : List Configuration)
    (same :
      List.Forall₂ SameCountControlConfiguration left right) :
    List.Forall₂ SameCountControlConfiguration
      (runFuel program fuel left) (runFuel program fuel right) := by
  induction fuel generalizing left right with
  | zero =>
      simpa [runFuel] using same
  | succ fuel inductionHypothesis =>
      simp only [runFuel]
      exact inductionHypothesis
        (stepMany program left) (stepMany program right)
        (stepMany_preserves_count_control program same)

end Tect.Universality
