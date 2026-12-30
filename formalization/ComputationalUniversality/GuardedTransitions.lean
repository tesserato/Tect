import Tect.Core.Types

namespace Tect.ComputationalUniversality

open Tect

/-- The number of occurrences of one artifact in a finite token multiset. -/
def artifactMultiplicity (artifacts : List ArtifactId)
    (artifact : ArtifactId) : Nat :=
  (artifacts.filter (fun candidate => candidate == artifact)).length

/-- The unbounded multiset state of an architecture, indexed by artifact ID. -/
abbrev ArtifactMarking := ArtifactId → Nat

/--
A minimal state predicate for resource-oriented architectures.

The absent guard is the inhibitor condition needed for zero tests. The
present guard is its positive counterpart. Both are evaluated against the
pre-transition marking.
-/
inductive ArtifactGuard where
  | absent (artifact : ArtifactId)
  | present (artifact : ArtifactId)
  deriving DecidableEq, Repr

/-- Evaluate one guard without changing the marking. -/
def ArtifactGuard.enabled (marking : ArtifactMarking) :
    ArtifactGuard → Bool
  | .absent artifact => decide (marking artifact = 0)
  | .present artifact => decide (0 < marking artifact)

/-- Whether every guard holds in the same pre-transition marking. -/
def guardsEnabled (marking : ArtifactMarking)
    (guards : List ArtifactGuard) : Bool :=
  guards.all (fun guard => guard.enabled marking)

/-- Whether the marking contains enough occurrences for a multiset input. -/
def resourcesAvailable (marking : ArtifactMarking)
    (consumes : List ArtifactId) : Prop :=
  ∀ artifact ∈ consumes, artifactMultiplicity consumes artifact ≤ marking artifact

instance (marking : ArtifactMarking) (consumes : List ArtifactId) :
    Decidable (resourcesAvailable marking consumes) := by
  unfold resourcesAvailable
  infer_instance

/--
A guarded transition has a finite control source and target, a conjunction of
state guards, and multiset input/output effects.

All guards and input requirements are checked against the same source
marking. Consumption and production are then applied atomically.
-/
structure GuardedTransition where
  source : FunctionId
  target : FunctionId
  guards : List ArtifactGuard := []
  consumes : List ArtifactId := []
  produces : List ArtifactId := []
  deriving Repr

/-- Whether a guarded transition can fire in a marking. -/
def GuardedTransition.enabled (transition : GuardedTransition)
    (marking : ArtifactMarking) : Bool :=
  guardsEnabled marking transition.guards &&
    decide (resourcesAvailable marking transition.consumes)

/--
Apply the transition's multiset effect. The transition's enabledness is a
separate precondition; natural subtraction makes this function total.
-/
def GuardedTransition.fire (transition : GuardedTransition)
    (marking : ArtifactMarking) : ArtifactMarking :=
  fun artifact =>
    marking artifact
      - artifactMultiplicity transition.consumes artifact
      + artifactMultiplicity transition.produces artifact

/-- A control location paired with its unbounded artifact marking. -/
structure GuardedConfiguration where
  control : FunctionId
  marking : ArtifactMarking

/-- One step of a finite guarded architecture; several transitions may fire. -/
def guardedSuccessors (architecture : List GuardedTransition)
    (configuration : GuardedConfiguration) : List GuardedConfiguration :=
  architecture.filterMap (fun transition =>
    if transition.source == configuration.control &&
        transition.enabled configuration.marking then
      some
        { control := transition.target
          marking := transition.fire configuration.marking }
    else
      none)

/-- A zero test is represented by an absence guard on one artifact. -/
def zeroTestTransition (source target : FunctionId)
    (artifact : ArtifactId) : GuardedTransition :=
  { source := source
    target := target
    guards := [.absent artifact] }

/-- A positive test followed by decrement consumes exactly one occurrence. -/
def positiveDecrementTransition (source target : FunctionId)
    (artifact : ArtifactId) : GuardedTransition :=
  { source := source
    target := target
    guards := [.present artifact]
    consumes := [artifact] }

/--
The zero and positive alternatives are mutually exclusive. This is the
atomic branch-selection property required by a conditional decrement.
-/
theorem zero_and_positive_guards_are_exclusive
    (marking : ArtifactMarking) (artifact : ArtifactId) :
    ¬ ((ArtifactGuard.absent artifact).enabled marking = true ∧
       (ArtifactGuard.present artifact).enabled marking = true) := by
  simp [ArtifactGuard.enabled]

/-- Exactly one of the zero and positive guards holds for every marking. -/
theorem zero_or_positive_guard_holds
    (marking : ArtifactMarking) (artifact : ArtifactId) :
    (ArtifactGuard.absent artifact).enabled marking = true ∨
      (ArtifactGuard.present artifact).enabled marking = true := by
  simp [ArtifactGuard.enabled]
  omega

/-- An absent guard is enabled exactly at zero multiplicity. -/
theorem absent_guard_iff_zero
    (marking : ArtifactMarking) (artifact : ArtifactId) :
    (ArtifactGuard.absent artifact).enabled marking = true ↔
      marking artifact = 0 := by
  simp [ArtifactGuard.enabled]

/-- A present guard is enabled exactly at positive multiplicity. -/
theorem present_guard_iff_positive
    (marking : ArtifactMarking) (artifact : ArtifactId) :
    (ArtifactGuard.present artifact).enabled marking = true ↔
      0 < marking artifact := by
  simp [ArtifactGuard.enabled]

/--
A transition that is enabled has enough input occurrences for every artifact.
The resource check and all guards use the same source marking.
-/
theorem enabled_implies_resources_available
    (transition : GuardedTransition) (marking : ArtifactMarking)
    (enabled : transition.enabled marking = true) :
    resourcesAvailable marking transition.consumes := by
  have resources :
      decide (resourcesAvailable marking transition.consumes) = true := by
    exact (Bool.and_eq_true _ _ |>.mp enabled).2
  exact of_decide_eq_true resources

/-- A successful transition never creates a negative artifact multiplicity. -/
theorem fire_nonnegative
    (transition : GuardedTransition) (marking : ArtifactMarking)
    (artifact : ArtifactId) :
    0 ≤ transition.fire marking artifact := by
  exact Nat.zero_le _

/--
A zero-test/decrement pair has a total, deterministic choice of branch at a
fixed source location: zero selects the preserving transition; positive
selects the consuming transition.
-/
theorem conditional_decrement_branch_choice
    (zeroTarget positiveTarget : FunctionId)
    (artifact : ArtifactId) (marking : ArtifactMarking) :
    ((zeroTestTransition 0 zeroTarget artifact).enabled marking = true ∧
        marking artifact = 0) ∨
      ((positiveDecrementTransition 0 positiveTarget artifact).enabled
          marking = true ∧
        0 < marking artifact) := by
  by_cases isZero : marking artifact = 0
  · left
    simp [zeroTestTransition, GuardedTransition.enabled,
      guardsEnabled, ArtifactGuard.enabled, isZero,
      resourcesAvailable, artifactMultiplicity]
  · right
    have positive : 0 < marking artifact := by omega
    simp [positiveDecrementTransition, GuardedTransition.enabled,
      guardsEnabled, ArtifactGuard.enabled, positive,
      resourcesAvailable, artifactMultiplicity]
    omega

end Tect.ComputationalUniversality
