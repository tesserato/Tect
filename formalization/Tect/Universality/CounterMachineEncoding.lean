import Tect.Universality.CounterMachine

namespace Tect.Universality

/-- Conditions attached to the alternative output branches of an encoded function. -/
inductive BranchCondition where
  | always
  | zero (counter : Counter)
  | positive (counter : Counter)
  deriving DecidableEq, Repr

/-- The state change performed by the fixed counter primitive on a branch. -/
inductive CounterEffect where
  | preserve
  | increment (counter : Counter)
  | decrement (counter : Counter)
  deriving DecidableEq, Repr

/--
A branch in the architecture-level representation of a machine instruction.
Its target is the function representing the next machine label.
-/
structure EncodedBranch where
  condition : BranchCondition
  effect : CounterEffect
  target : Nat
  deriving Repr

/--
The abstract Tect function corresponding to one machine instruction.
The function label is its stable architectural identity.
-/
structure EncodedFunction where
  label : Nat
  branches : List EncodedBranch
  deriving Repr

/-- A graph-shaped Tect architecture indexed by machine labels. -/
abbrev EncodedArchitecture := Nat → EncodedFunction

/--
Translate one machine instruction into a Tect function contract with
branch-specific continuations. The branch effects are interpreted by the
fixed counter components, not by arbitrary user-defined computation.
-/
def encodeInstruction (label : Nat) : Instruction → EncodedFunction
  | .halt =>
      { label := label, branches := [] }
  | .increment counter target =>
      { label := label
        branches :=
          [{ condition := .always
             effect := .increment counter
             target := target }] }
  | .decrementOrJump counter zeroTarget positiveTarget =>
      { label := label
        branches :=
          [ { condition := .zero counter
              effect := .preserve
              target := zeroTarget }
          , { condition := .positive counter
              effect := .decrement counter
              target := positiveTarget } ] }

/-- Encode every program-counter label as one Tect function node. -/
def encodeMachine (machine : Machine) : EncodedArchitecture :=
  fun label => encodeInstruction label (machine label)

/-- Evaluate a branch guard against the current abstract counter resources. -/
def branchEnabled (state : Configuration) : BranchCondition → Bool
  | .always => true
  | .zero counter => decide (counterValue state counter = 0)
  | .positive counter => decide (counterValue state counter ≠ 0)

/-- Apply the restricted effect of one of the fixed counter primitives. -/
def applyCounterEffect (state : Configuration) : CounterEffect → Configuration
  | .preserve => state
  | .increment counter =>
      writeCounter state counter (counterValue state counter + 1)
  | .decrement counter =>
      writeCounter state counter (counterValue state counter - 1)

/-- The successor configurations selected by an encoded function's branches. -/
def encodedSuccessors (function : EncodedFunction)
    (state : Configuration) : List Configuration :=
  function.branches.filterMap (fun branch =>
    if branchEnabled state branch.condition then
      some (jump (applyCounterEffect state branch.effect) branch.target)
    else
      none)

/-- Execute one function node in an encoded architecture. -/
def encodedStep (architecture : EncodedArchitecture)
    (state : Configuration) : List Configuration :=
  encodedSuccessors (architecture state.pc) state

/--
The encoded graph has exactly the same one-step behavior as its source
two-counter machine: halt has no successor; every other instruction has
exactly its machine successor.
-/
theorem encoded_step_correct
    (machine : Machine) (state : Configuration) :
    encodedStep (encodeMachine machine) state =
      match step machine state with
      | none => []
      | some next => [next] := by
  cases instruction : machine state.pc with
  | halt =>
      simp [encodedStep, encodeMachine, encodeInstruction,
        encodedSuccessors, instruction, step]
  | increment counter target =>
      simp [encodedStep, encodeMachine, encodeInstruction,
        encodedSuccessors, instruction, step, branchEnabled,
        applyCounterEffect, jump, counterValue, writeCounter]
  | decrementOrJump counter zeroTarget positiveTarget =>
      by_cases isZero : counterValue state counter = 0
      · simp [encodedStep, encodeMachine, encodeInstruction,
          encodedSuccessors, instruction, step, branchEnabled,
          applyCounterEffect, isZero, jump, counterValue, writeCounter]
      · simp [encodedStep, encodeMachine, encodeInstruction,
          encodedSuccessors, instruction, step, branchEnabled,
          applyCounterEffect, isZero, jump, counterValue, writeCounter]

/--
Evaluate an encoded architecture for a finite number of transitions.
The fallback case is defensive: the encoding theorem below guarantees that
an architecture produced by `encodeMachine` never has multiple successors.
-/
def runEncodedFuel (architecture : EncodedArchitecture) :
    Nat → Configuration → RunResult
  | 0, state => .fuelExhausted state
  | fuel + 1, state =>
      match encodedStep architecture state with
      | [] => .halted state
      | next :: [] => runEncodedFuel architecture fuel next
      | _ => .fuelExhausted state

/-- Running the encoded architecture is observationally equal to running the machine. -/
theorem runEncodedMachineFuel_correct
    (machine : Machine) (fuel : Nat) (state : Configuration) :
    runEncodedFuel (encodeMachine machine) fuel state =
      runFuel machine fuel state := by
  induction fuel generalizing state with
  | zero =>
      rfl
  | succ fuel ih =>
      cases h : step machine state with
      | none =>
          simp [runEncodedFuel, runFuel, encoded_step_correct, h]
      | some next =>
          simp [runEncodedFuel, runFuel, encoded_step_correct, h, ih]

end Tect.Universality
