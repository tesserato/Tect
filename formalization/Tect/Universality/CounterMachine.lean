import Tect.Core.Types

namespace Tect.Universality

/-- The two registers of a deterministic two-counter machine. -/
inductive Counter where
  | left
  | right
  deriving DecidableEq, BEq, Repr

/--
A Minsky-machine instruction. The zero and positive destinations of
`decrementOrJump` are independent: a positive counter is decremented before
control transfers to the positive destination.
-/
inductive Instruction where
  | halt
  | increment (counter : Counter) (next : Nat)
  | decrementOrJump (counter : Counter) (zeroTarget : Nat) (positiveTarget : Nat)
  deriving DecidableEq, Repr

/-- A machine is an instruction table indexed by its program counter. -/
abbrev Machine := Nat → Instruction

/-- Runtime configuration of a two-counter machine. -/
structure Configuration where
  pc : Nat
  left : Nat
  right : Nat
  deriving DecidableEq, Repr

/-- Read one counter. -/
def counterValue (state : Configuration) (counter : Counter) : Nat :=
  match counter with
  | .left => state.left
  | .right => state.right

/-- Replace one counter without changing the other. -/
def writeCounter (state : Configuration) (counter : Counter) (value : Nat) :
    Configuration :=
  match counter with
  | .left => { state with left := value }
  | .right => { state with right := value }

/-- Change only the program counter. -/
def jump (state : Configuration) (target : Nat) : Configuration :=
  { state with pc := target }

/--
One atomic machine transition. `none` denotes a halted configuration;
the machine is otherwise deterministic.
-/
def step (machine : Machine) (state : Configuration) :
    Option Configuration :=
  match machine state.pc with
  | .halt => none
  | .increment counter target =>
      some (jump
        (writeCounter state counter (counterValue state counter + 1))
        target)
  | .decrementOrJump counter zeroTarget positiveTarget =>
      if counterValue state counter = 0 then
        some (jump state zeroTarget)
      else
        some (jump
          (writeCounter state counter (counterValue state counter - 1))
          positiveTarget)

/-- A finite execution either reaches a halt instruction or exhausts its fuel. -/
inductive RunResult where
  | halted (state : Configuration)
  | fuelExhausted (state : Configuration)
  deriving Repr

/--
Run for at most `fuel` transitions. Fuel exhaustion is kept distinct from
halting; it is not evidence that the machine terminates.
-/
def runFuel (machine : Machine) : Nat → Configuration → RunResult
  | 0, state => .fuelExhausted state
  | fuel + 1, state =>
      match step machine state with
      | none => .halted state
      | some next => runFuel machine fuel next

/-- The transition relation is deterministic. -/
theorem step_deterministic
    (machine : Machine) (state first second : Configuration)
    (firstStep : step machine state = some first)
    (secondStep : step machine state = some second) :
    first = second := by
  rw [firstStep] at secondStep
  injection secondStep

/-- Incrementing a selected counter increases it by exactly one. -/
theorem writeCounter_increment
    (state : Configuration) (counter : Counter) :
    counterValue
      (writeCounter state counter (counterValue state counter + 1))
      counter = counterValue state counter + 1 := by
  cases counter <;> simp [counterValue, writeCounter]

/-- Writing one counter leaves the other counter unchanged. -/
theorem writeCounter_preserves_other
    (state : Configuration) (counter : Counter) :
    counterValue
      (writeCounter state counter (counterValue state counter + 1))
      (match counter with
       | .left => .right
       | .right => .left) =
      counterValue state (match counter with
       | .left => .right
       | .right => .left) := by
  cases counter <;> simp [counterValue, writeCounter]

/-- An increment instruction advances to its declared target. -/
theorem increment_uses_declared_target
    (machine : Machine) (state : Configuration)
    (counter : Counter) (target : Nat)
    (instruction : machine state.pc = .increment counter target) :
    step machine state =
      some (jump
        (writeCounter state counter (counterValue state counter + 1))
        target) := by
  simp [step, instruction]

/-- A zero counter takes the zero branch without changing either counter. -/
theorem zero_branch_preserves_counters
    (machine : Machine) (state : Configuration)
    (counter : Counter) (zeroTarget positiveTarget : Nat)
    (instruction :
      machine state.pc =
        .decrementOrJump counter zeroTarget positiveTarget)
    (isZero : counterValue state counter = 0) :
    step machine state = some (jump state zeroTarget) := by
  simp [step, instruction, isZero, jump]

/-- A positive counter is decremented and takes the positive branch. -/
theorem positive_branch_decrements
    (machine : Machine) (state : Configuration)
    (counter : Counter) (zeroTarget positiveTarget : Nat)
    (instruction :
      machine state.pc =
        .decrementOrJump counter zeroTarget positiveTarget)
    (isPositive : counterValue state counter ≠ 0) :
    step machine state =
      some (jump
        (writeCounter state counter (counterValue state counter - 1))
        positiveTarget) := by
  simp [step, instruction, isPositive, jump]

/-- A halted instruction has no successor configuration. -/
theorem halt_has_no_successor
    (machine : Machine) (state : Configuration)
    (instruction : machine state.pc = .halt) :
    step machine state = none := by
  simp [step, instruction]

end Tect.Universality
