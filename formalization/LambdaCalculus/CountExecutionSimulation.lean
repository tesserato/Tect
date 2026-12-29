import LambdaCalculus.CountTransitionModel

namespace Tect.Universality

open Tect
open Tect.Semantics

/-- A graph configuration containing only control and per-artifact counts. -/
structure CountConfiguration where
  control : ControlState
  supply : ArtifactSupplyVector

/-- Project a concrete runtime configuration to its count-only view. -/
def countConfigurationView (configuration : Configuration) :
    CountConfiguration :=
  { control := configuration.control
    supply := poolArtifactSupply configuration.state.available }

/--
A concrete configuration refines a count configuration when their control
states agree, the concrete pool has exactly the abstract artifact supply,
and the concrete runtime identity invariant holds.
-/
def RefinesCountConfiguration
    (concrete : Configuration) (abstract : CountConfiguration) : Prop :=
  concrete.control = abstract.control ∧
    (∀ artifact,
      artifactSupply artifact concrete.state.available =
        abstract.supply artifact) ∧
    RuntimeIdentityInvariant concrete.state

/-- One step of the count-only graph semantics. -/
def countStepConfiguration (program : Program)
    (configuration : CountConfiguration) : List CountConfiguration :=
  match configuration.control with
  | .completed => [configuration]
  | .blocked _ => [configuration]
  | .ready functionId =>
      match program.findFunction functionId with
      | none =>
          [{ control := .blocked functionId,
             supply := configuration.supply }]
      | some function =>
          match countExecuteFunction program configuration.supply function with
          | none =>
              [{ control := .blocked functionId,
                 supply := configuration.supply }]
          | some successors =>
              successors.flatMap (fun successor =>
                (countContinueFromBranch program successor.1 successor.2).map
                  (fun control =>
                    { control := control, supply := successor.1 }))

/-- Advance every count-only path by one transition. -/
def countStepMany (program : Program)
    (frontier : List CountConfiguration) : List CountConfiguration :=
  frontier.flatMap (countStepConfiguration program)

/--
Explore a count-only frontier for a bounded number of graph transitions.
This mirrors runFuel but does not retain token-level runtime data.
-/
def countRunFuel (program : Program) :
    Nat → List CountConfiguration → List CountConfiguration
  | 0, frontier => frontier
  | fuel + 1, frontier =>
      countRunFuel program fuel (countStepMany program frontier)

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

private theorem continueFromBranch_preserves_state_view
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
Pair a concrete continuation list with the count model's control list. The
concrete continuation does not change its state, so its supply and runtime
invariant are shared by every successor.
-/
private theorem continueFromBranch_refines_count_list
    (program : Program) (state : State) (branch : OutputBranch)
    (supply : ArtifactSupplyVector)
    (invariant : RuntimeIdentityInvariant state)
    (supplyEqual : ∀ artifact,
      artifactSupply artifact state.available = supply artifact) :
    List.Forall₂ RefinesCountConfiguration
      (continueFromBranch program state branch)
      ((countContinueFromBranch program supply branch).map
        (fun control => ({ control := control, supply := supply } :
          CountConfiguration)) ) := by
  have vectorEqual :
      poolArtifactSupply state.available = supply :=
    funext supplyEqual
  have controlsEqual :
      (continueFromBranch program state branch).map
          Configuration.control =
        countContinueFromBranch program supply branch := by
    calc
      (continueFromBranch program state branch).map
          Configuration.control =
        countContinueFromBranch program
          (poolArtifactSupply state.available) branch :=
        continueFromBranch_eq_count_model
          program state branch invariant
      _ = countContinueFromBranch program supply branch := by
        rw [vectorEqual]
  induction h : continueFromBranch program state branch generalizing
      supply with
  | nil =>
      simp at controlsEqual
  | cons head tail inductionHypothesis =>
      cases abstractControls : countContinueFromBranch program supply branch with
      | nil =>
          simp [abstractControls] at controlsEqual
      | cons abstractHead abstractTail =>
          simp only [List.map_cons] at controlsEqual
          rcases List.cons.inj controlsEqual with
            ⟨headControlEqual, tailControlsEqual⟩
          have headStateEqual :=
            continueFromBranch_preserves_state_view
              program state branch head (by simp [h])
          have headInvariant : RuntimeIdentityInvariant head.state := by
            rw [headStateEqual]
            exact invariant
          have headSupply : ∀ artifact,
              artifactSupply artifact head.state.available =
                supply artifact := by
            intro artifact
            rw [headStateEqual]
            exact supplyEqual artifact
          have headRelated : RefinesCountConfiguration head
              { control := abstractHead, supply := supply } := by
            exact ⟨headControlEqual, headSupply, headInvariant⟩
          have tailMembers : ∀ configuration ∈ tail,
              configuration.state = state := by
            intro configuration member
            have listMember :
                configuration ∈ head :: tail :=
              List.mem_cons_of_mem head member
            exact continueFromBranch_preserves_state_view
              program state branch configuration (by
                rw [h]
                exact listMember)
          have tailRelated :=
            inductionHypothesis abstractTail tailControlsEqual
              tailMembers
          simpa [abstractControls] using
            List.Forall₂.cons headRelated tailRelated

/--
One concrete graph transition is simulated exactly by one count-only
transition. Every concrete successor has a corresponding count successor
with the same control and artifact supply.
-/
theorem stepConfiguration_refines_count_step
    (program : Program) (configuration : Configuration)
    (invariant : RuntimeIdentityInvariant configuration.state) :
    List.Forall₂ RefinesCountConfiguration
      (stepConfiguration program configuration)
      (countStepConfiguration program
        (countConfigurationView configuration)) := by
  cases configuration with
  | mk control state =>
      cases control with
      | completed =>
          exact List.Forall₂.cons
            ⟨rfl, by intro artifact; rfl, invariant⟩
            List.Forall₂.nil
      | blocked functionId =>
          exact List.Forall₂.cons
            ⟨rfl, by intro artifact; rfl, invariant⟩
            List.Forall₂.nil
      | ready functionId =>
          cases lookup : program.findFunction functionId with
          | none =>
              simpa [stepConfiguration, countStepConfiguration,
                countConfigurationView, lookup] using
                (List.Forall₂.cons
                  (show RefinesCountConfiguration
                    { control := .blocked functionId, state := state }
                    { control := .blocked functionId,
                      supply := poolArtifactSupply state.available } from
                    ⟨rfl, by intro artifact; rfl, invariant⟩)
                  List.Forall₂.nil)
          | some function =>
              cases execution :
                  executeFunction program state function with
              | none =>
                  have countExecutionNone :
                      countExecuteFunction program
                        (poolArtifactSupply state.available) function = none := by
                    have successEqual :=
                      executeFunction_isSome_eq_count_model
                        program state function invariant
                    simp [execution] at successEqual
                    cases countExecution :
                        countExecuteFunction program
                          (poolArtifactSupply state.available) function with
                    | none => rfl
                    | some successors =>
                        simp [countExecution] at successEqual
                  simpa [stepConfiguration, countStepConfiguration,
                    countConfigurationView, lookup, execution,
                    countExecutionNone] using
                    (List.Forall₂.cons
                      (show RefinesCountConfiguration
                        { control := .blocked functionId, state := state }
                        { control := .blocked functionId,
                          supply := poolArtifactSupply state.available } from
                        ⟨rfl, by intro artifact; rfl, invariant⟩)
                      List.Forall₂.nil)
              | some successors =>
                  obtain ⟨countSuccessors, countExecution, successorsRelated⟩ :=
                    executeFunction_refines_count_model
                      program state function invariant successors execution
                  have continuationsRelated :=
                    forall₂_flatMap
                      (fun actual abstract =>
                        actual.2 = abstract.2 ∧
                          (∀ artifact,
                            artifactSupply artifact actual.1.available =
                              abstract.1 artifact) ∧
                          RuntimeIdentityInvariant actual.1)
                      RefinesCountConfiguration
                      (fun actual =>
                        continueFromBranch program actual.1 actual.2)
                      (fun abstract =>
                        (countContinueFromBranch program abstract.1 abstract.2).map
                          (fun control =>
                            ({ control := control, supply := abstract.1 } :
                              CountConfiguration)))
                      (by
                        intro actual abstract related
                        rcases related with
                          ⟨branchesEqual, supplyEqual, actualInvariant⟩
                        cases branchesEqual
                        exact continueFromBranch_refines_count_list
                          program actual.1 abstract.2 abstract.1
                          actualInvariant supplyEqual)
                      successorsRelated
                  simpa [stepConfiguration, countStepConfiguration,
                    countConfigurationView, lookup, execution,
                    countExecution] using continuationsRelated

private theorem stepMany_refines_count_stepMany
    (program : Program) {concrete abstract : List Configuration}
    (related :
      List.Forall₂ RefinesCountConfiguration concrete abstract) :
    List.Forall₂ RefinesCountConfiguration
      (stepMany program concrete)
      (countStepMany program abstract) := by
  apply forall₂_flatMap
    RefinesCountConfiguration RefinesCountConfiguration
    (stepConfiguration program) (countStepConfiguration program)
    (by
      intro concreteConfiguration abstractConfiguration relatedConfiguration
      exact stepConfiguration_refines_count_step
        program concreteConfiguration relatedConfiguration.2.2)
    related

/--
Every finite-fuel concrete graph frontier is related to the frontier of the
count-only transition system. This is a forward-and-backward path pairing:
each concrete successor is matched with an abstract count successor, and
vice versa, at every finite execution depth.
-/
theorem runFuel_refines_countRunFuel
    (program : Program) (fuel : Nat)
    (concrete abstract : List Configuration)
    (related :
      List.Forall₂ RefinesCountConfiguration concrete abstract) :
    List.Forall₂ RefinesCountConfiguration
      (runFuel program fuel concrete)
      (countRunFuel program fuel abstract) := by
  induction fuel generalizing concrete abstract with
  | zero =>
      simpa [runFuel, countRunFuel] using related
  | succ fuel inductionHypothesis =>
      simp only [runFuel, countRunFuel]
      exact inductionHypothesis
        (stepMany program concrete) (countStepMany program abstract)
        (stepMany_refines_count_stepMany program related)

end Tect.Universality
