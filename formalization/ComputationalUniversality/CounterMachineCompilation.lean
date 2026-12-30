import ComputationalUniversality.GuardedTransitions
import TuringMachine.CounterMachine

namespace Tect.ComputationalUniversality

open Tect
open Tect.Universality

/-- The counter-machine configuration, not the Tect execution one. -/
abbrev Configuration := Tect.Universality.Configuration

/--
The two counters are represented by the multiplicities of two distinct
artifact IDs. Other artifact IDs are left available for later extensions.
-/
def counterArtifact : Counter → ArtifactId
  | .left => 0
  | .right => 1

/-- Embed a two-counter state in the artifact-multiplicity marking. -/
def encodeCounterMarking (state : Configuration) : ArtifactMarking
  | 0 => state.left
  | 1 => state.right
  | _ => 0

/-- Embed the machine program counter and both counters in a Tect state. -/
def encodeCounterConfiguration (state : Configuration) :
    GuardedConfiguration :=
  { control := state.pc
    marking := encodeCounterMarking state }

/-- Close the remaining marking equalities pointwise. -/
macro "marking_ext" : tactic =>
  `(tactic|
    (all_goals
      funext artifact
      rcases artifact with _ | _ | n <;>
        simp_all [GuardedTransition.fire, artifactMultiplicity,
          encodeCounterMarking, counterArtifact, writeCounter,
          counterValue]))

/-- Compile one counter-machine instruction into guarded Tect transitions. -/
def encodeCounterInstruction (label : FunctionId) :
    Instruction → List GuardedTransition
  | .halt => []
  | .increment counter target =>
      [{ source := label
         target := target
         produces := [counterArtifact counter] }]
  | .decrementOrJump counter zeroTarget positiveTarget =>
      [ zeroTestTransition label zeroTarget (counterArtifact counter)
      , positiveDecrementTransition label positiveTarget
          (counterArtifact counter) ]

/-- The encoded instruction has exactly the source machine's branch choice. -/
theorem encodeCounterInstruction_step_correct
    (label : FunctionId) (instruction : Instruction)
    (state : Configuration) (labelMatches : state.pc = label) :
    guardedSuccessors (encodeCounterInstruction label instruction)
        (encodeCounterConfiguration state) =
      match step (fun _ => instruction) state with
      | none => []
      | some next => [encodeCounterConfiguration next] := by
  cases instruction with
  | halt =>
      simp [encodeCounterInstruction, guardedSuccessors, step,
        labelMatches]
  | increment counter target =>
      cases counter <;>
        simp [encodeCounterInstruction, guardedSuccessors,
          GuardedTransition.enabled, guardsEnabled,
          GuardedTransition.fire, resourcesAvailable,
          artifactMultiplicity, encodeCounterConfiguration,
          encodeCounterMarking, counterArtifact, step, jump,
          writeCounter, counterValue, labelMatches]
      marking_ext
  | decrementOrJump counter zeroTarget positiveTarget =>
      by_cases isZero : counterValue state counter = 0
      · cases counter <;>
          simp only [counterValue] at isZero <;>
          simp [encodeCounterInstruction, guardedSuccessors,
            GuardedTransition.enabled, guardsEnabled,
            ArtifactGuard.enabled, GuardedTransition.fire,
            resourcesAvailable, artifactMultiplicity,
            encodeCounterConfiguration, encodeCounterMarking,
            counterArtifact, zeroTestTransition,
            positiveDecrementTransition, step, jump,
            writeCounter, counterValue, labelMatches, isZero]
        marking_ext
      · have isPositive : 0 < counterValue state counter := by omega
        cases counter <;>
          simp only [counterValue] at isZero isPositive <;>
          simp [encodeCounterInstruction, guardedSuccessors,
            GuardedTransition.enabled, guardsEnabled,
            ArtifactGuard.enabled, GuardedTransition.fire,
            resourcesAvailable, artifactMultiplicity,
            encodeCounterConfiguration, encodeCounterMarking,
            counterArtifact, zeroTestTransition,
            positiveDecrementTransition, step, jump,
            writeCounter, counterValue, labelMatches,
            isZero, isPositive, Nat.succ_le]
        marking_ext


/-- A finite instruction table with implicit halting outside its code. -/
structure FiniteCounterMachine where
  code : List (Nat × Instruction)
  labelsUnique : (code.map Prod.fst).Nodup

/-- Look up a finite machine instruction by program-counter label. -/
def lookupFiniteInstruction (code : List (Nat × Instruction))
    (label : Nat) : Option Instruction :=
  (code.find? (fun entry => entry.1 == label)).map Prod.snd

/-- Execute one instruction from a finite machine, if the label is declared. -/
def finiteMachineStep (machine : FiniteCounterMachine)
    (state : Configuration) : Option Configuration :=
  match lookupFiniteInstruction machine.code state.pc with
  | none => none
  | some instruction =>
      step (fun _ => instruction) state

/-- Compile a finite instruction table into a finite guarded architecture. -/
def encodeFiniteCode (code : List (Nat × Instruction)) :
    List GuardedTransition :=
  code.flatMap (fun entry =>
    encodeCounterInstruction entry.1 entry.2)

/-- Compiling a nonempty table compiles its head, then its tail. -/
theorem encodeFiniteCode_cons (entry : Nat × Instruction)
    (rest : List (Nat × Instruction)) :
    encodeFiniteCode (entry :: rest) =
      encodeCounterInstruction entry.1 entry.2 ++ encodeFiniteCode rest := by
  simp [encodeFiniteCode]

/-- The finite machine's static guarded-transition architecture. -/
def encodeFiniteCounterMachine (machine : FiniteCounterMachine) :
    List GuardedTransition :=
  encodeFiniteCode machine.code

/-- Every compiled transition retains the label of its source instruction. -/
private theorem encodeCounterInstruction_source
    (label : Nat) (instruction : Instruction)
    (transition : GuardedTransition)
    (member : transition ∈ encodeCounterInstruction label instruction) :
    transition.source = label := by
  cases instruction with
  | halt =>
      simp [encodeCounterInstruction] at member
  | increment counter target =>
      simp [encodeCounterInstruction] at member
      subst transition
      rfl
  | decrementOrJump counter zeroTarget positiveTarget =>
      simp [encodeCounterInstruction, zeroTestTransition,
        positiveDecrementTransition] at member
      rcases member with first | second
      · subst transition
        rfl
      · subst transition
        rfl

/-- A source label in a compiled code block belongs to the source table. -/
private theorem encodeFiniteCode_source_mem
    (code : List (Nat × Instruction))
    (transition : GuardedTransition)
    (member : transition ∈ encodeFiniteCode code) :
    transition.source ∈ code.map Prod.fst := by
  unfold encodeFiniteCode at member
  rcases List.mem_flatMap.mp member with
    ⟨entry, entryMember, transitionMember⟩
  have sourceEq :=
    encodeCounterInstruction_source entry.1 entry.2 transition
      transitionMember
  exact List.mem_map.mpr ⟨entry, entryMember, sourceEq.symm⟩

/-- Concatenating architectures concatenates their one-step successor lists. -/
theorem guardedSuccessors_append
    (first second : List GuardedTransition)
    (configuration : GuardedConfiguration) :
    guardedSuccessors (first ++ second) configuration =
      guardedSuccessors first configuration ++
        guardedSuccessors second configuration := by
  simp [guardedSuccessors, List.filterMap_append]

/--
If no transition has the current control location as its source, the
architecture has no successor at this configuration.
-/
private theorem guardedSuccessors_nil_of_sources_away
    (architecture : List GuardedTransition)
    (configuration : GuardedConfiguration)
    (sourcesAway :
      ∀ transition, transition ∈ architecture →
        transition.source ≠ configuration.control) :
    guardedSuccessors architecture configuration = [] := by
  induction architecture with
  | nil =>
      simp [guardedSuccessors]
  | cons transition rest inductionHypothesis =>
      have headAway := sourcesAway transition (by simp)
      have restAway :
          ∀ candidate, candidate ∈ rest →
            candidate.source ≠ configuration.control := by
        intro candidate member
        exact sourcesAway candidate (by simp [member])
      have headNotEqual :
          (transition.source == configuration.control) = false := by
        simp [headAway]
      have restNil := inductionHypothesis restAway
      simp only [guardedSuccessors, List.filterMap_cons, headNotEqual,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte] at restNil ⊢
      exact restNil

/-- Every transition compiled from an instruction has its declared source. -/
private theorem encoded_instruction_sources_away
    (label : Nat) (instruction : Instruction)
    (configuration : GuardedConfiguration)
    (labelMismatch : label ≠ configuration.control) :
    ∀ transition, transition ∈ encodeCounterInstruction label instruction →
      transition.source ≠ configuration.control := by
  intro transition member sourceMatches
  have sourceEq :=
    encodeCounterInstruction_source label instruction transition member
  exact labelMismatch (sourceEq.symm.trans sourceMatches)

/-- No transition in a later code suffix can jump backward to its prefix label. -/
private theorem encoded_suffix_sources_away
    (headLabel : Nat) (rest : List (Nat × Instruction))
    (configuration : GuardedConfiguration)
    (headMatches : headLabel = configuration.control)
    (headNotRest : headLabel ∉ rest.map Prod.fst) :
    ∀ transition, transition ∈ encodeFiniteCode rest →
      transition.source ≠ configuration.control := by
  intro transition member sourceMatches
  have sourceMember := encodeFiniteCode_source_mem rest transition member
  have sourceEqHead : transition.source = headLabel :=
    sourceMatches.trans headMatches.symm
  have headMember : headLabel ∈ rest.map Prod.fst := by
    rw [sourceEqHead] at sourceMember
    exact sourceMember
  exact headNotRest headMember

/--
A finite instruction table and its statically compiled guarded architecture
have exactly the same one-step behavior. Duplicate source labels are excluded
because they would otherwise create multiple transition alternatives.
-/
theorem encodeFiniteCode_step_correct
    (code : List (Nat × Instruction))
    (labelsUnique : (code.map Prod.fst).Nodup)
    (state : Configuration) :
    guardedSuccessors (encodeFiniteCode code)
        (encodeCounterConfiguration state) =
      match lookupFiniteInstruction code state.pc with
      | none => []
      | some instruction =>
          match step (fun _ => instruction) state with
          | none => []
          | some next => [encodeCounterConfiguration next] := by
  induction code generalizing state with
  | nil =>
      simp [encodeFiniteCode, lookupFiniteInstruction, guardedSuccessors]
  | cons entry rest inductionHypothesis =>
      rcases List.nodup_cons.mp labelsUnique with
        ⟨headNotRest, restUnique⟩
      by_cases labelMatches : entry.1 = state.pc
      · have lookupHead :
            lookupFiniteInstruction (entry :: rest) state.pc =
              some entry.2 := by
          simp [lookupFiniteInstruction, labelMatches]
        have headStep :=
          encodeCounterInstruction_step_correct
            entry.1 entry.2 state labelMatches.symm
        have headMatches :
            entry.1 = (encodeCounterConfiguration state).control := by
          simpa [encodeCounterConfiguration] using labelMatches
        have restAway :=
          encoded_suffix_sources_away entry.1 rest
            (encodeCounterConfiguration state) headMatches headNotRest
        rw [encodeFiniteCode_cons,
          guardedSuccessors_append,
          headStep,
          guardedSuccessors_nil_of_sources_away
            (encodeFiniteCode rest)
            (encodeCounterConfiguration state) restAway,
          lookupHead]
        simp
      · have lookupTail :
            lookupFiniteInstruction (entry :: rest) state.pc =
              lookupFiniteInstruction rest state.pc := by
          simp [lookupFiniteInstruction, labelMatches]
        have headAway :=
          encoded_instruction_sources_away
            entry.1 entry.2 (encodeCounterConfiguration state)
            labelMatches
        rw [encodeFiniteCode_cons,
          guardedSuccessors_append,
          guardedSuccessors_nil_of_sources_away
            (encodeCounterInstruction entry.1 entry.2)
            (encodeCounterConfiguration state) headAway]
        simpa [lookupTail] using
          inductionHypothesis restUnique state

/-- View a finite instruction table through the total machine interface. -/
def finiteMachineView (machine : FiniteCounterMachine) : Machine :=
  fun label =>
    match lookupFiniteInstruction machine.code label with
    | none => .halt
    | some instruction => instruction

/-- The finite-table step agrees with the existing machine semantics. -/
theorem finiteMachineStep_eq_step
    (machine : FiniteCounterMachine) (state : Configuration) :
    finiteMachineStep machine state =
      step (finiteMachineView machine) state := by
  unfold finiteMachineStep finiteMachineView
  cases lookup : lookupFiniteInstruction machine.code state.pc <;>
    simp [step, lookup]

/-- The finite machine compiler preserves all one-step outcomes. -/
theorem finiteCounterMachine_step_correct
    (machine : FiniteCounterMachine) (state : Configuration) :
    guardedSuccessors (encodeFiniteCounterMachine machine)
        (encodeCounterConfiguration state) =
      match finiteMachineStep machine state with
      | none => []
      | some next => [encodeCounterConfiguration next] := by
  have encoded :=
    encodeFiniteCode_step_correct machine.code machine.labelsUnique state
  simp only [encodeFiniteCounterMachine, finiteMachineStep]
  rw [encoded]
  cases lookupFiniteInstruction machine.code state.pc <;> rfl

/-- Result of bounded execution of a guarded architecture. -/
inductive GuardedRunResult where
  | halted (state : GuardedConfiguration)
  | fuelExhausted (state : GuardedConfiguration)
  | branching (state : GuardedConfiguration)

/--
Run a guarded architecture for at most the supplied fuel. A branching result
is retained explicitly; it cannot be confused with halting or fuel exhaustion.
-/
def runGuardedArchitectureFuel (architecture : List GuardedTransition) :
    Nat → GuardedConfiguration → GuardedRunResult
  | 0, state => .fuelExhausted state
  | fuel + 1, state =>
      match guardedSuccessors architecture state with
      | [] => .halted state
      | [next] => runGuardedArchitectureFuel architecture fuel next
      | _ => .branching state

/--
The statically compiled guarded architecture preserves every finite-fuel
outcome of its finite two-counter machine. In particular, it introduces no
extra branch and does not confuse fuel exhaustion with halting.
-/
theorem runGuardedArchitectureFuel_correct
    (machine : FiniteCounterMachine) (fuel : Nat)
    (state : Configuration) :
    runGuardedArchitectureFuel (encodeFiniteCounterMachine machine)
        fuel (encodeCounterConfiguration state) =
      match runFuel (finiteMachineView machine) fuel state with
      | .halted finalState =>
          .halted (encodeCounterConfiguration finalState)
      | .fuelExhausted finalState =>
          .fuelExhausted (encodeCounterConfiguration finalState) := by
  induction fuel generalizing state with
  | zero =>
      simp [runGuardedArchitectureFuel, runFuel]
  | succ fuel inductionHypothesis =>
      cases finiteStep : finiteMachineStep machine state with
      | none =>
          have stepNone :
              step (finiteMachineView machine) state = none := by
            rw [← finiteMachineStep_eq_step]
            exact finiteStep
          simp [runGuardedArchitectureFuel,
            finiteCounterMachine_step_correct, finiteStep,
            runFuel, stepNone]
      | some next =>
          have stepSome :
              step (finiteMachineView machine) state = some next := by
            rw [← finiteMachineStep_eq_step]
            exact finiteStep
          simp [runGuardedArchitectureFuel,
            finiteCounterMachine_step_correct, finiteStep,
            runFuel, stepSome, inductionHypothesis]

/--
Interpreting the instruction selected by a finite table is exactly one
guarded-transition step. This theorem isolates the finite dispatch operation
from the local instruction semantics.
-/
theorem finiteArchitectureStep_correct
    (machine : FiniteCounterMachine) (state : Configuration) :
    (match lookupFiniteInstruction machine.code state.pc with
     | none => []
     | some instruction =>
         guardedSuccessors
           (encodeCounterInstruction state.pc instruction)
           (encodeCounterConfiguration state)) =
      match finiteMachineStep machine state with
      | none => []
      | some next => [encodeCounterConfiguration next] := by
  unfold finiteMachineStep
  cases lookup : lookupFiniteInstruction machine.code state.pc with
  | none =>
      simp [lookup]
  | some instruction =>
      simp only [lookup]
      exact encodeCounterInstruction_step_correct
        state.pc instruction state rfl


end Tect.ComputationalUniversality
