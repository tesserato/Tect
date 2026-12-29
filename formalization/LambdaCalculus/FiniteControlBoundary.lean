import LambdaCalculus.FinitePlaceBoundary

namespace Tect.Universality

open Tect
open Tect.Semantics

/--
The finite control-location universe of a fixed program: its entry point,
all declared function IDs, and all explicit continuation targets appearing
in static output branches.
-/
def programControlUniverse (program : Program) : List FunctionId :=
  program.entrypoint ::
    (program.functions.map (fun function => function.id) ++
      program.functions.flatMap (fun function =>
        function.produces.filterMap (fun branch => branch.next)))

/-- A control state is supported by the finite control universe of a program. -/
def ProgramControlSupported
    (program : Program) : ControlState → Prop
  | .ready functionId => functionId ∈ programControlUniverse program
  | .blocked functionId => functionId ∈ programControlUniverse program
  | .completed => True

/-- Every declared function ID belongs to the program's control universe. -/
theorem function_id_mem_programControlUniverse
    (program : Program) (function : FunctionDefinition)
    (member : function ∈ program.functions) :
    function.id ∈ programControlUniverse program := by
  apply List.mem_cons_of_mem
  apply List.mem_append.mpr
  exact Or.inl (List.mem_map.mpr ⟨function, member, rfl⟩)

/-- Every static continuation target belongs to the program's control universe. -/
theorem static_branch_target_mem_programControlUniverse
    (program : Program) (function : FunctionDefinition)
    (functionMember : function ∈ program.functions)
    (branch : OutputBranch)
    (branchMember : branch ∈ function.produces)
    (target : FunctionId) (targetEq : branch.next = some target) :
    target ∈ programControlUniverse program := by
  apply List.mem_cons_of_mem
  apply List.mem_append.mpr
  apply Or.inr
  apply List.mem_flatMap.mpr
  refine ⟨function, functionMember, ?_⟩
  apply List.mem_filterMap.mpr
  exact ⟨branch, branchMember, targetEq⟩

/-- A branch in the operational output-branch list has a static target. -/
theorem functionOutputBranch_target_supported
    (program : Program) (function : FunctionDefinition)
    (functionMember : function ∈ program.functions)
    (branch : OutputBranch)
    (branchMember : branch ∈ functionOutputBranches function)
    (target : FunctionId) (targetEq : branch.next = some target) :
    target ∈ programControlUniverse program := by
  have nonempty : function.produces.isEmpty = false := by
    intro empty
    simp [functionOutputBranches, empty] at branchMember
  have staticMember : branch ∈ function.produces := by
    simpa [functionOutputBranches, nonempty] using branchMember
  exact static_branch_target_mem_programControlUniverse
    program function functionMember branch staticMember target targetEq

/-- A successful lookup returns a function declared in the program. -/
private theorem findFunction_result_mem
    (program : Program) (functionId : FunctionId)
    (function : FunctionDefinition)
    (found : program.findFunction functionId = some function) :
    function ∈ program.functions := by
  induction program.functions with
  | nil =>
      simp [Program.findFunction] at found
  | cons head tail inductionHypothesis =>
      by_cases matches : head.id == functionId
      · simp [Program.findFunction, matches] at found
        cases found
        simp
      · simp [Program.findFunction, matches] at found
        exact List.mem_cons_of_mem head (inductionHypothesis found)

/--
A branch emitted by a successful function execution is one of that
function's static output branches, or the implicit terminal branch.
-/
private theorem executeFunction_branch_mem
    (program : Program) (state : State)
    (function : FunctionDefinition)
    (successors : List (State × OutputBranch))
    (execution :
      executeFunction program state function = some successors)
    (successor : State × OutputBranch)
    (member : successor ∈ successors) :
    successor.2 ∈ functionOutputBranches function := by
  unfold executeFunction at execution
  cases matched :
      matchInputs program function.consumes state.available [] with
  | none =>
      simp [matched] at execution
  | some matchedResult =>
      rcases matchedResult with ⟨remaining, expanded, constants⟩
      let nextState : State :=
        { available := remaining
          usedConstants := constants ++ state.usedConstants
          nextTokenId := state.nextTokenId }
      have branchesEquality :
          branchSuccessors nextState expanded
              (functionOutputBranches function) = successors := by
        simpa [nextState, functionOutputBranches] using execution
      rw [← branchesEquality] at member
      unfold branchSuccessors at member
      rcases List.mem_map.mp member with
        ⟨branch, branchMember, successorEquality⟩
      cases successorEquality
      exact branchMember

/--
Continuation selection only produces completed states, declared function IDs,
or an explicit target supplied by the branch.
-/
theorem continueFromBranch_preserves_program_control
    (program : Program) (state : State) (branch : OutputBranch)
    (branchTargetsSupported :
      ∀ target, branch.next = some target →
        target ∈ programControlUniverse program) :
    ∀ configuration ∈ continueFromBranch program state branch,
      ProgramControlSupported program configuration.control := by
  cases next : branch.next with
  | some target =>
      intro configuration member
      simp [continueFromBranch, next] at member
      subst configuration
      exact branchTargetsSupported target next
  | none =>
      intro configuration member
      simp [continueFromBranch, next] at member
      split at member
      · simp at member
        subst configuration
        trivial
      · rcases List.mem_map.mp member with
          ⟨candidate, candidateMember, configurationEquality⟩
        cases configurationEquality
        exact function_id_mem_programControlUniverse
          program candidate (List.mem_filter.mp candidateMember).1

/-- One step preserves the finite control universe. -/
theorem stepConfiguration_preserves_program_control
    (program : Program) (configuration : Configuration)
    (supported : ProgramControlSupported program configuration.control) :
    ∀ successor ∈ stepConfiguration program configuration,
      ProgramControlSupported program successor.control := by
  cases configuration with
  | mk control state =>
      cases control with
      | completed =>
          intro successor member
          simpa [stepConfiguration] using member
      | blocked functionId =>
          intro successor member
          simpa [stepConfiguration] using member
      | ready functionId =>
          cases lookup : program.findFunction functionId with
          | none =>
              intro successor member
              simp [stepConfiguration, lookup] at member
              subst successor
              exact supported
          | some function =>
              have functionMember :=
                findFunction_result_mem program functionId function lookup
              cases execution :
                  executeFunction program state function with
              | none =>
                  intro successor member
                  simp [stepConfiguration, lookup, execution] at member
                  subst successor
                  exact supported
              | some successors =>
                  intro successor member
                  simp only [stepConfiguration, lookup, execution,
                    List.mem_flatMap] at member
                  rcases member with ⟨branchSuccessor, branchMember,
                    continuationMember⟩
                  have branchMemberStatic :=
                    executeFunction_branch_mem program state function
                      successors execution branchSuccessor branchMember
                  have targetsSupported :
                      ∀ target, branchSuccessor.2.next = some target →
                        target ∈ programControlUniverse program :=
                    functionOutputBranch_target_supported
                      program function functionMember branchSuccessor.2
                      branchMemberStatic
                  exact continueFromBranch_preserves_program_control
                    program branchSuccessor.1 branchSuccessor.2
                    targetsSupported successor continuationMember

/-- Advancing a frontier preserves the finite control universe. -/
theorem stepMany_preserves_program_control
    (program : Program) (frontier : List Configuration)
    (supported : ∀ configuration ∈ frontier,
      ProgramControlSupported program configuration.control) :
    ∀ successor ∈ stepMany program frontier,
      ProgramControlSupported program successor.control := by
  intro successor member
  unfold stepMany at member
  rcases List.mem_flatMap.mp member with
    ⟨configuration, configurationMember, stepMember⟩
  exact stepConfiguration_preserves_program_control
    program configuration (supported configuration configurationMember)
    successor stepMember

/-- Finite-fuel execution preserves control support from any supported frontier. -/
theorem runFuel_preserves_program_control
    (program : Program) (fuel : Nat) (frontier : List Configuration)
    (supported : ∀ configuration ∈ frontier,
      ProgramControlSupported program configuration.control)
    (configuration : Configuration)
    (member : configuration ∈ runFuel program fuel frontier) :
    ProgramControlSupported program configuration.control := by
  induction fuel generalizing frontier with
  | zero =>
      simpa [runFuel] using supported configuration member
  | succ fuel inductionHypothesis =>
      apply inductionHypothesis
        (frontier := stepMany program frontier)
      · intro next nextMember
        exact stepMany_preserves_program_control
          program frontier supported next nextMember
      · simpa [runFuel] using member

/--
Every finite-fuel execution from the program's initial configuration uses
only its finite control universe, without requiring the program to be well
formed. Unresolved explicit targets simply lead to a blocked state at an ID
already included in the static target list.
-/
theorem initial_runFuel_preserves_program_control
    (program : Program) (fuel : Nat)
    (configuration : Configuration)
    (member :
      configuration ∈
        runFuel program fuel [initialConfiguration program]) :
    ProgramControlSupported program configuration.control := by
  apply runFuel_preserves_program_control
    program fuel [initialConfiguration program]
  · intro initial initialMember
    simp at initialMember
    subst initial
    simp [ProgramControlSupported, programControlUniverse,
      initialConfiguration]
  · exact member

/--
The complete concrete state space reached by a fixed program has a finite
control-location universe and a finite artifact-place universe. The artifact
claim requires the runtime unique-ID invariant used by the count abstraction.
-/
theorem initial_runFuel_preserves_finite_control_and_places
    (program : Program) (entry : FunctionDefinition)
    (entrypointResolves :
      program.findFunction program.entrypoint = some entry)
    (entryIdsUnique : RuntimeOccurrenceIdsUnique entry.consumes)
    (fuel : Nat) (configuration : Configuration)
    (member :
      configuration ∈
        runFuel program fuel [initialConfiguration program]) :
    ProgramControlSupported program configuration.control ∧
      ArtifactSupplySupported
        (poolArtifactSupply configuration.state.available)
        (programArtifactUniverse program) := by
  constructor
  · exact initial_runFuel_preserves_program_control
      program fuel configuration member
  · intro artifact notInUniverse
    exact initial_runFuel_preserves_program_universe
      program entry entrypointResolves entryIdsUnique fuel
      configuration member artifact notInUniverse

private theorem forall₂_exists_left_related
    {α β : Type} {relation : α → β → Prop}
    {left : List α} {right : List β}
    (related : List.Forall₂ relation left right) :
    ∀ value, value ∈ right →
      ∃ counterpart, counterpart ∈ left ∧ relation counterpart value := by
  induction related with
  | nil =>
      intro value member
      simp at member
  | cons head tail inductionHypothesis =>
      intro value member
      rcases List.mem_cons.mp member with headMember | tailMember
      · subst value
        exact ⟨_, by simp, head⟩
      · obtain ⟨counterpart, counterpartMember, counterpartRelated⟩ :=
          inductionHypothesis value tailMember
        exact ⟨counterpart,
          List.mem_cons_of_mem _ counterpartMember,
          counterpartRelated⟩

/--
The count-only frontier is finite in both control and artifact dimensions:
every configuration has one of the program's statically determined control
locations, and no nonzero artifact count outside the program's fixed place
universe.
-/
theorem countRunFuel_initial_preserves_finite_control_and_places
    (program : Program) (entry : FunctionDefinition)
    (entrypointResolves :
      program.findFunction program.entrypoint = some entry)
    (entryIdsUnique : RuntimeOccurrenceIdsUnique entry.consumes)
    (fuel : Nat) (configuration : CountConfiguration)
    (member :
      configuration ∈
        countRunFuel program fuel
          [countConfigurationView (initialConfiguration program)]) :
    ProgramControlSupported program configuration.control ∧
      ArtifactSupplySupported configuration.supply
        (programArtifactUniverse program) := by
  have initialInvariant :=
    initialConfiguration_preserves_runtime_identity_invariant
      program entry entrypointResolves entryIdsUnique
  have initialRelated :
      List.Forall₂ RefinesCountConfiguration
        [initialConfiguration program]
        [countConfigurationView (initialConfiguration program)] := by
    apply List.Forall₂.cons
    · exact ⟨rfl, by intro artifact; rfl, initialInvariant⟩
    · exact List.Forall₂.nil
  have pairedFrontiers :=
    runFuel_refines_countRunFuel program fuel
      [initialConfiguration program]
      [countConfigurationView (initialConfiguration program)]
      initialRelated
  obtain ⟨concreteConfiguration, concreteMember, refinement⟩ :=
    forall₂_exists_left_related pairedFrontiers configuration member
  have concreteControl :=
    initial_runFuel_preserves_program_control
      program fuel concreteConfiguration concreteMember
  have countSupport :=
    countRunFuel_initial_preserves_program_universe
      program fuel configuration member
  exact ⟨by simpa [refinement.1] using concreteControl, countSupport⟩

end Tect.Universality
