import LambdaCalculus.CountExecutionSimulation

namespace Tect.Universality

open Tect
open Tect.Semantics

/--
A count vector is supported by a finite artifact universe when every place
outside that universe has zero supply.
-/
def ArtifactSupplySupported
    (supply : ArtifactSupplyVector) (universe : List ArtifactId) : Prop :=
  ∀ artifact, artifact ∉ universe → supply artifact = 0

/--
The fixed artifact universe of a program consists of artifact identifiers
appearing in its initial input, any function input contract, or any static
output branch. This includes referenced but currently unavailable artifacts,
so every transition vector is supported by the same finite place universe.
-/
def programArtifactUniverse (program : Program) : List ArtifactId :=
  (initialConfiguration program).state.available.map Token.artifact ++
    program.functions.flatMap (fun function =>
      function.consumes.map Token.artifact) ++
    program.functions.flatMap (fun function =>
      function.produces.flatMap (fun branch =>
        branch.outputs.map Token.artifact))

private theorem artifactOccurrenceCount_zero_of_notin
    (artifact : ArtifactId) (tokens : List Token)
    (notPresent : artifact ∉ tokens.map Token.artifact) :
    artifactOccurrenceCount artifact tokens = 0 := by
  induction tokens with
  | nil =>
      rfl
  | cons token rest inductionHypothesis =>
      have headDifferent : token.artifact ≠ artifact := by
        intro equality
        apply notPresent
        simp [equality]
      have tailNotPresent : artifact ∉ rest.map Token.artifact := by
        intro member
        apply notPresent
        simp [member]
      simp [artifactOccurrenceCount, headDifferent,
        inductionHypothesis tailNotPresent]

theorem artifactSupply_zero_of_notin
    (artifact : ArtifactId) (tokens : List Token)
    (notPresent : artifact ∉ tokens.map Token.artifact) :
    artifactSupply artifact tokens = 0 := by
  exact artifactOccurrenceCount_zero_of_notin
    artifact tokens notPresent

/-- Every concrete token pool has finite artifact support. -/
theorem poolArtifactSupply_has_finite_support
    (available : List Token) :
    ArtifactSupplySupported (poolArtifactSupply available)
      (available.map Token.artifact) := by
  intro artifact notPresent
  exact artifactSupply_zero_of_notin artifact available notPresent

/-- The initial count configuration is supported by the program universe. -/
theorem initialCountConfiguration_supported
    (program : Program) :
    ArtifactSupplySupported
      (poolArtifactSupply (initialConfiguration program).state.available)
      (programArtifactUniverse program) := by
  intro artifact notPresent
  apply artifactSupply_zero_of_notin
  intro member
  apply notPresent
  exact List.mem_append.mpr (Or.inl member)

/-- An input-consumption update cannot introduce a new artifact place. -/
theorem countAfterFunctionInputs_preserves_support
    (program : Program) (function : FunctionDefinition)
    (supply : ArtifactSupplyVector) (universe : List ArtifactId)
    (supported : ArtifactSupplySupported supply universe) :
    ArtifactSupplySupported
      (countAfterFunctionInputs program function supply) universe := by
  intro artifact notPresent
  simp [countAfterFunctionInputs, supported artifact notPresent]

/-- Adding a finite output list preserves finite support. -/
theorem countAfterBranchOutputs_preserves_support
    (supply : ArtifactSupplyVector) (outputs : List Token)
    (universe : List ArtifactId)
    (supplySupported : ArtifactSupplySupported supply universe)
    (outputsSupported :
      ∀ token ∈ outputs, token.artifact ∈ universe) :
    ArtifactSupplySupported
      (countAfterBranchOutputs supply outputs)
      (universe ++ outputs.map Token.artifact) := by
  intro artifact notPresent
  have supplyNotPresent : artifact ∉ universe := by
    intro member
    apply notPresent
    exact List.mem_append.mpr (Or.inl member)
  have outputNotPresent : artifact ∉ outputs.map Token.artifact := by
    intro member
    apply notPresent
    exact List.mem_append.mpr (Or.inr member)
  have supplyZero := supplySupported artifact supplyNotPresent
  have outputZero := artifactSupply_zero_of_notin
    artifact outputs outputNotPresent
  simp [countAfterBranchOutputs, supplyZero, outputZero]

/-- Every branch output in a program is drawn from its fixed static universe. -/
theorem functionOutputBranch_outputs_supported
    (program : Program) (function : FunctionDefinition)
    (functionMember : function ∈ program.functions)
    (branch : OutputBranch)
    (branchMember : branch ∈ functionOutputBranches function)
    (token : Token) (tokenMember : token ∈ branch.outputs) :
    token.artifact ∈ programArtifactUniverse program := by
  by_cases empty : function.produces.isEmpty
  · simp [functionOutputBranches, empty] at branchMember
  · have branchInFunction : branch ∈ function.produces := by
      simpa [functionOutputBranches, empty] using branchMember
    apply List.mem_append.mpr
    right
    apply List.mem_append.mpr
    right
    apply List.mem_flatMap.mpr
    refine ⟨function, functionMember, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨branch, branchInFunction, ?_⟩
    exact List.mem_map.mpr ⟨token, tokenMember, rfl⟩


/-- Demand is zero for an artifact absent from the input contract. -/
theorem artifactDemand_zero_of_notin
    (artifact : ArtifactId) (requirements : List Token)
    (notPresent : artifact ∉ requirements.map Token.artifact) :
    artifactDemand artifact requirements = 0 :=
  artifactSupply_zero_of_notin artifact requirements notPresent


private theorem findFunction_member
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
A successful count execution preserves the fixed finite artifact universe.
Every new nonzero place must occur in a static output branch.
-/
theorem countExecuteFunction_preserves_program_universe
    (program : Program) (function : FunctionDefinition)
    (functionMember : function ∈ program.functions)
    (supply : ArtifactSupplyVector)
    (supported : ArtifactSupplySupported supply
      (programArtifactUniverse program))
    (successors : List (ArtifactSupplyVector × OutputBranch))
    (execution :
      countExecuteFunction program supply function = some successors) :
    ∀ successor ∈ successors,
      ArtifactSupplySupported successor.1
        (programArtifactUniverse program) := by
  unfold countExecuteFunction at execution
  cases eligible : countCanExecute program supply function with
  | false =>
      simp [eligible] at execution
  | true =>
      simp [eligible] at execution
      cases execution
      intro successor member
      simp only [List.mem_map] at member
      rcases member with ⟨branch, branchMember, successorEquality⟩
      cases successorEquality
      have inputSupported :=
        countAfterFunctionInputs_preserves_support
          program function supply (programArtifactUniverse program)
          supported
      exact countAfterBranchOutputs_preserves_support
        (countAfterFunctionInputs program function supply)
        branch.outputs (programArtifactUniverse program)
        inputSupported
        (by
          intro token tokenMember
          exact functionOutputBranch_outputs_supported
            program function functionMember branch branchMember
            token tokenMember)

/-- One count-only transition preserves the program's finite place universe. -/
theorem countStepConfiguration_preserves_program_universe
    (program : Program) (configuration : CountConfiguration)
    (supported : ArtifactSupplySupported configuration.supply
      (programArtifactUniverse program)) :
    ∀ successor ∈ countStepConfiguration program configuration,
      ArtifactSupplySupported successor.supply
        (programArtifactUniverse program) := by
  cases configuration.control with
  | completed =>
      simpa [countStepConfiguration] using supported
  | blocked functionId =>
      simpa [countStepConfiguration] using supported
  | ready functionId =>
      cases lookup : program.findFunction functionId with
      | none =>
          simpa [countStepConfiguration, lookup] using supported
      | some function =>
          cases execution :
              countExecuteFunction program configuration.supply function with
          | none =>
              simpa [countStepConfiguration, lookup, execution] using
                supported
          | some successors =>
              have functionMember :=
                findFunction_member program functionId function lookup
              have successorsSupported :=
                countExecuteFunction_preserves_program_universe
                  program function functionMember configuration.supply
                  supported successors execution
              intro successor member
              unfold countStepConfiguration at member
              simp only [lookup, execution, Option.some.injEq,
                List.mem_flatMap] at member
              rcases member with ⟨branchSuccessor, branchMember,
                continuationMember⟩
              simp only [List.mem_map] at continuationMember
              rcases continuationMember with
                ⟨control, controlMember, successorEquality⟩
              cases successorEquality
              exact successorsSupported branchSuccessor branchMember

/-- Advancing a whole count frontier preserves its fixed artifact universe. -/
theorem countStepMany_preserves_program_universe
    (program : Program) (frontier : List CountConfiguration)
    (supported : ∀ configuration ∈ frontier,
      ArtifactSupplySupported configuration.supply
        (programArtifactUniverse program)) :
    ∀ successor ∈ countStepMany program frontier,
      ArtifactSupplySupported successor.supply
        (programArtifactUniverse program) := by
  intro successor member
  unfold countStepMany at member
  rcases List.mem_flatMap.mp member with
    ⟨configuration, configurationMember, stepMember⟩
  exact countStepConfiguration_preserves_program_universe
    program configuration (supported configuration configurationMember)
    successor stepMember

/--
Every finite-fuel count-only frontier from the program's initial
configuration uses only the finite artifact universe fixed by that program.
-/
theorem countRunFuel_initial_preserves_program_universe
    (program : Program) (fuel : Nat) :
    ∀ configuration ∈
      countRunFuel program fuel
        [countConfigurationView (initialConfiguration program)],
      ArtifactSupplySupported configuration.supply
        (programArtifactUniverse program) := by
  have initialSupported :
      ∀ configuration ∈
          [countConfigurationView (initialConfiguration program)],
        ArtifactSupplySupported configuration.supply
          (programArtifactUniverse program) := by
    intro configuration member
    simp at member
    subst configuration
    exact initialCountConfiguration_supported program
  induction fuel with
  | zero =>
      simpa [countRunFuel] using initialSupported
  | succ fuel inductionHypothesis =>
      simp only [countRunFuel]
      apply inductionHypothesis
      exact countStepMany_preserves_program_universe
        program _ initialSupported

/-- A member of a pool gives that artifact a strictly positive occurrence count. -/
private theorem artifactOccurrenceCount_pos_of_mem
    (artifact : ArtifactId) (tokens : List Token)
    (token : Token) (member : token ∈ tokens)
    (sameArtifact : token.artifact = artifact) :
    0 < artifactOccurrenceCount artifact tokens := by
  induction tokens with
  | nil =>
      simp at member
  | cons head rest inductionHypothesis =>
      rcases List.mem_cons.mp member with headEqual | tailMember
      · subst head
        simp [artifactOccurrenceCount, sameArtifact]
      · by_cases headMatches : head.artifact == artifact
        · simp [artifactOccurrenceCount, headMatches]
        · have tailPositive :=
            inductionHypothesis tailMember sameArtifact
          simp [artifactOccurrenceCount, headMatches, tailPositive]

/--
Lift a pointwise relation between two lists to an existential witness for
each member of the left list.
-/
private theorem forall₂_exists_related
    {α β : Type} {relation : α → β → Prop}
    {left : List α} {right : List β}
    (related : List.Forall₂ relation left right) :
    ∀ value, value ∈ left →
      ∃ counterpart, counterpart ∈ right ∧ relation value counterpart := by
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
Every concrete configuration reachable within finite fuel from the resolved
entry point has no nonzero artifact supply outside the program's fixed
initial-input-plus-static-output universe.
-/
theorem initial_runFuel_preserves_program_universe
    (program : Program) (entry : FunctionDefinition)
    (entrypointResolves :
      program.findFunction program.entrypoint = some entry)
    (entryIdsUnique : RuntimeOccurrenceIdsUnique entry.consumes)
    (fuel : Nat) (configuration : Configuration)
    (member :
      configuration ∈
        runFuel program fuel [initialConfiguration program]) :
    ∀ artifact, artifact ∉ programArtifactUniverse program →
      artifactSupply artifact configuration.state.available = 0 := by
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
  obtain ⟨abstractConfiguration, abstractMember, refinement⟩ :=
    forall₂_exists_related pairedFrontiers configuration member
  have abstractSupport :=
    countRunFuel_initial_preserves_program_universe
      program fuel abstractConfiguration abstractMember
  intro artifact notInUniverse
  rw [refinement.2.1 artifact]
  exact abstractSupport artifact notInUniverse

/--
All token occurrences in every finite-fuel concrete execution frontier use
only artifact IDs present in the program's fixed finite artifact universe.
This is the token-level form of the count-support theorem.
-/
theorem initial_runFuel_tokens_in_program_universe
    (program : Program) (entry : FunctionDefinition)
    (entrypointResolves :
      program.findFunction program.entrypoint = some entry)
    (entryIdsUnique : RuntimeOccurrenceIdsUnique entry.consumes)
    (fuel : Nat) (configuration : Configuration)
    (member :
      configuration ∈
        runFuel program fuel [initialConfiguration program]) :
    ∀ token ∈ configuration.state.available,
      token.artifact ∈ programArtifactUniverse program := by
  intro token tokenMember
  by_contra notInUniverse
  have positive :=
    artifactOccurrenceCount_pos_of_mem token.artifact
      configuration.state.available token tokenMember rfl
  have zero :=
    initial_runFuel_preserves_program_universe
      program entry entrypointResolves entryIdsUnique fuel
      configuration member token.artifact notInUniverse
  rw [zero] at positive
  omega

end Tect.Universality
