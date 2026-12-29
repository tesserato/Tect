import ComputationalUniversality.GuardedTransitions
import TuringMachine.CounterMachine

namespace Tect.ComputationalUniversality

open Tect
open Tect.Universality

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
def encodeFiniteCounterMachine (machine : FiniteCounterMachine) :
    List GuardedTransition :=
  machine.code.flatMap (fun entry =>
    encodeCounterInstruction entry.1 entry.2)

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
  | decrementOrJump counter zeroTarget positiveTarget =>
      by_cases isZero : counterValue state counter = 0
      · cases counter <;>
          simp [encodeCounterInstruction, guardedSuccessors,
            GuardedTransition.enabled, guardsEnabled,
            ArtifactGuard.enabled, GuardedTransition.fire,
            resourcesAvailable, artifactMultiplicity,
            encodeCounterConfiguration, encodeCounterMarking,
            counterArtifact, zeroTestTransition,
            positiveDecrementTransition, step, jump,
            writeCounter, counterValue, labelMatches, isZero]
      · have isPositive : 0 < counterValue state counter := by omega
        cases counter <;>
          simp [encodeCounterInstruction, guardedSuccessors,
            GuardedTransition.enabled, guardsEnabled,
            ArtifactGuard.enabled, GuardedTransition.fire,
            resourcesAvailable, artifactMultiplicity,
            encodeCounterConfiguration, encodeCounterMarking,
            counterArtifact, zeroTestTransition,
            positiveDecrementTransition, step, jump,
            writeCounter, counterValue, labelMatches,
            isZero, isPositive]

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
      simp [lookup, encodeCounterInstruction_step_correct
        state.pc instruction state rfl]

/--
The finite encoding contains only the transitions declared by its finite
instruction table. Unlisted labels have no outgoing transition and therefore
represent halting control locations.
-/
theorem finite_encoding_has_no_transition_from_undeclared_label
    (machine : FiniteCounterMachine) (state : Configuration)
    (notDeclared :
      lookupFiniteInstruction machine.code state.pc = none) :
    guardedSuccessors (encodeFiniteCounterMachine machine)
        (encodeCounterConfiguration state) = [] := by
  unfold guardedSuccessors encodeFiniteCounterMachine
  induction machine.code with
  | nil =>
      simp
  | cons entry rest inductionHypothesis =>
      simp only [List.flatMap_cons, List.flatMap]
      by_cases labelMatches : entry.1 = state.pc
      · have found :
            lookupFiniteInstruction (entry :: rest) state.pc =
              some entry.2 := by
          simp [lookupFiniteInstruction, labelMatches]
        rw [found] at notDeclared
        cases notDeclared
      · simp [lookupFiniteInstruction, labelMatches] at notDeclared
        simp [labelMatches, inductionHypothesis notDeclared]

end Tect.ComputationalUniversality
