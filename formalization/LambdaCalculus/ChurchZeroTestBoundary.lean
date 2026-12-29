import LambdaCalculus.BetaAlphaCompatibility
import LambdaCalculus.CountNetMonotonicity

namespace Tect.Universality

open LambdaTerm

/-- Church encoding of the Boolean value true. -/
def churchTrue : LambdaTerm :=
  .lam 0 (.lam 1 (.var 0))

/-- Church encoding of the Boolean value false. -/
def churchFalse : LambdaTerm :=
  .lam 0 (.lam 1 (.var 1))

/-- Church numeral zero. -/
def churchZero : LambdaTerm :=
  .lam 2 (.lam 3 (.var 3))

/-- Church numeral one. -/
def churchOne : LambdaTerm :=
  .lam 2 (.lam 3 (.app (.var 2) (.var 3)))

/-- The constant function that returns Church false. -/
def churchFalseFunction : LambdaTerm :=
  .lam 4 churchFalse

/--
Church-encoded zero test: apply the numeral to the constant-false function
and the true value. Zero returns true; every positive numeral returns false.
-/
def churchIsZero : LambdaTerm :=
  .lam 5
    (.app
      (.app (.var 5) churchFalseFunction)
      churchTrue)

/-- The first beta step of the zero-test application to Church zero. -/
theorem churchIsZero_zero_step_one :
    Beta
      (.app churchIsZero churchZero)
      (.app (.app churchZero churchFalseFunction) churchTrue) := by
  apply Beta.contract
  simp [churchIsZero, churchZero, churchFalseFunction,
    churchFalse, churchTrue, substitute]

/-- Church zero selects its second argument, which is Church true. -/
theorem churchIsZero_zero_step_two :
    Beta
      (.app (.app churchZero churchFalseFunction) churchTrue)
      (.app (.lam 3 (.var 3)) churchTrue) := by
  apply Beta.applicationFunction
  apply Beta.contract
  simp [churchZero, substitute]

/-- Applying the identity function to Church true returns Church true. -/
theorem churchIsZero_zero_step_three :
    Beta
      (.app (.lam 3 (.var 3)) churchTrue)
      churchTrue := by
  apply Beta.contract
  simp [churchTrue, substitute]

/-- The zero test of Church zero reduces to Church true in three steps. -/
theorem churchIsZero_zero_reduces_true :
    BetaMulti (.app churchIsZero churchZero) churchTrue := by
  exact BetaMulti.step churchIsZero_zero_step_one
    (BetaMulti.step churchIsZero_zero_step_two
      (BetaMulti.step churchIsZero_zero_step_three
        (BetaMulti.refl churchTrue)))

/-- The first beta step of the zero-test application to Church one. -/
theorem churchIsZero_one_step_one :
    Beta
      (.app churchIsZero churchOne)
      (.app (.app churchOne churchFalseFunction) churchTrue) := by
  apply Beta.contract
  simp [churchIsZero, churchOne, churchFalseFunction,
    churchFalse, churchTrue, substitute]

/-- Church one applies its function argument once. -/
theorem churchIsZero_one_step_two :
    Beta
      (.app (.app churchOne churchFalseFunction) churchTrue)
      (.app
        (.lam 3 (.app churchFalseFunction (.var 3)))
        churchTrue) := by
  apply Beta.applicationFunction
  apply Beta.contract
  simp [churchOne, substitute]

/-- The one-step numeral reduces to the constant-false function applied to true. -/
theorem churchIsZero_one_step_three :
    Beta
      (.app
        (.lam 3 (.app churchFalseFunction (.var 3)))
        churchTrue)
      (.app churchFalseFunction churchTrue) := by
  apply Beta.contract
  simp [churchFalseFunction, churchFalse, churchTrue, substitute]

/-- The constant-false function returns Church false. -/
theorem churchIsZero_one_step_four :
    Beta (.app churchFalseFunction churchTrue) churchFalse := by
  apply Beta.contract
  simp [churchFalseFunction, churchFalse, churchTrue, substitute, freeVariables]

/-- The zero test of Church one reduces to Church false in four steps. -/
theorem churchIsZero_one_reduces_false :
    BetaMulti (.app churchIsZero churchOne) churchFalse := by
  exact BetaMulti.step churchIsZero_one_step_one
    (BetaMulti.step churchIsZero_one_step_two
      (BetaMulti.step churchIsZero_one_step_three
        (BetaMulti.step churchIsZero_one_step_four
          (BetaMulti.refl churchFalse))))

/--
The Church zero-test reduction distinguishes zero from one by its resulting
Boolean abstraction.
-/
theorem church_zero_test_distinguishes_zero_and_one :
    BetaMulti (.app churchIsZero churchZero) churchTrue ∧
      BetaMulti (.app churchIsZero churchOne) churchFalse :=
  ⟨churchIsZero_zero_reduces_true, churchIsZero_one_reduces_false⟩

/--
A restricted unary count representation of a Church numeral: its value is
the number of occurrences at one artifact place. All other artifact counts
are held fixed by the base vector.
-/
def unaryChurchSupply
    (base : ArtifactSupplyVector) (artifact : ArtifactId) (value : Nat) :
    ArtifactSupplyVector :=
  fun candidate =>
    if candidate = artifact then value else base candidate

/-- The unary marking for zero is component-wise below the marking for one. -/
theorem unaryChurchSupply_zero_le_one
    (base : ArtifactSupplyVector) (artifact : ArtifactId) :
    ArtifactSupplyLE
      (unaryChurchSupply base artifact 0)
      (unaryChurchSupply base artifact 1) := by
  intro candidate
  by_cases sameArtifact : candidate = artifact <;>
    simp [unaryChurchSupply, sameArtifact]

/--
A faithful unary-count zero-test would make one fixed true-result phase
reachable from the zero marking, but not from the one marking, without
changing the starting phase or any other artifact count.
-/
def UnaryChurchZeroTestFaithful
    (program : Program) (sourcePhase trueResultPhase : CountNetPhase)
    (base : ArtifactSupplyVector) (artifact : ArtifactId) : Prop :=
  CountNetPhaseReachable program sourcePhase trueResultPhase
      (unaryChurchSupply base artifact 0) ∧
    ¬ CountNetPhaseReachable program sourcePhase trueResultPhase
      (unaryChurchSupply base artifact 1)

/--
The count-net model cannot faithfully implement the Church zero test under
the restricted unary representation described above. The Church source
program distinguishes zero from one, but count-net reachability is monotone
when only that artifact count is increased.
-/
theorem churchZeroTest_unaryCountControlSimulation_impossible
    (program : Program) (sourcePhase trueResultPhase : CountNetPhase)
    (base : ArtifactSupplyVector) (artifact : ArtifactId) :
    ¬ UnaryChurchZeroTestFaithful
      program sourcePhase trueResultPhase base artifact := by
  intro faithful
  have supplyOrder :=
    unaryChurchSupply_zero_le_one base artifact
  have oneReachable :=
    CountNetPhaseReachable.monotone
      program sourcePhase trueResultPhase
      (unaryChurchSupply base artifact 0)
      (unaryChurchSupply base artifact 1)
      supplyOrder faithful.1
  exact faithful.2 oneReachable

/--
The Church term itself realizes the two different Boolean outcomes that the
restricted count representation would have to preserve.
-/
theorem churchZeroTest_source_distinguishes_zero_and_one :
    BetaMulti (.app churchIsZero churchZero) churchTrue ∧
      BetaMulti (.app churchIsZero churchOne) churchFalse :=
  church_zero_test_distinguishes_zero_and_one

/--
The unary restriction is a special case of a more general statement:
no pair of component-wise ordered count markings can encode the two
different outcomes of Church's zero test as reachability of one fixed
true-result phase from one fixed starting phase.
-/
theorem churchZeroTest_impossible_for_ordered_markings
    (program : Program) (sourcePhase trueResultPhase : CountNetPhase)
    (zeroMarking oneMarking : ArtifactSupplyVector)
    (ordered : ArtifactSupplyLE zeroMarking oneMarking) :
    ¬ (CountNetPhaseReachable program sourcePhase trueResultPhase zeroMarking ∧
        ¬ CountNetPhaseReachable program sourcePhase trueResultPhase oneMarking) := by
  intro faithful
  exact faithful.2
    (CountNetPhaseReachable.monotone
      program sourcePhase trueResultPhase
      zeroMarking oneMarking ordered faithful.1)

/--
Any numeral encoding whose zero marking is component-wise below its one
marking fails the same fixed-phase Church zero-test observation, regardless
of how many artifact places are used.
-/
theorem churchZeroTest_not_representable_by_ordered_zero_one
    (program : Program) (sourcePhase trueResultPhase : CountNetPhase)
    (encode : Nat → ArtifactSupplyVector)
    (zeroBelowOne : ArtifactSupplyLE (encode 0) (encode 1)) :
    ¬ (CountNetPhaseReachable program sourcePhase trueResultPhase (encode 0) ∧
        ¬ CountNetPhaseReachable program sourcePhase trueResultPhase (encode 1)) :=
  churchZeroTest_impossible_for_ordered_markings
    program sourcePhase trueResultPhase (encode 0) (encode 1) zeroBelowOne

/--
Affine count representation of a unary numeral over any finite or infinite
set of artifact places: each increment adds a fixed nonnegative vector.
-/
def affineChurchSupply
    (base increment : ArtifactSupplyVector) (value : Nat) :
    ArtifactSupplyVector :=
  fun artifact => base artifact + value * increment artifact

/-- Zero's affine marking is below one under component-wise count ordering. -/
theorem affineChurchSupply_zero_le_one
    (base increment : ArtifactSupplyVector) :
    ArtifactSupplyLE
      (affineChurchSupply base increment 0)
      (affineChurchSupply base increment 1) := by
  intro artifact
  simp [affineChurchSupply]

/--
No affine multi-place additive encoding of Church numerals can make a fixed
true-result phase reachable only for zero. This applies regardless of how
many artifact places carry the unary counter.
-/
theorem churchZeroTest_not_representable_by_affine_count_encoding
    (program : Program) (sourcePhase trueResultPhase : CountNetPhase)
    (base increment : ArtifactSupplyVector) :
    ¬ (CountNetPhaseReachable program sourcePhase trueResultPhase
          (affineChurchSupply base increment 0) ∧
        ¬ CountNetPhaseReachable program sourcePhase trueResultPhase
          (affineChurchSupply base increment 1)) :=
  churchZeroTest_impossible_for_ordered_markings
    program sourcePhase trueResultPhase
    (affineChurchSupply base increment 0)
    (affineChurchSupply base increment 1)
    (affineChurchSupply_zero_le_one base increment)

/--
The explicit class of ordered count-vector Church zero-test encodings ruled
out by monotonicity. The numeral is represented by an arbitrary artifact-count
vector; the initial phase and the distinct true/false result phases are fixed;
and zero's marking is component-wise below one's marking. Each Boolean
outcome is required to have its own reachable result phase.
-/
def OrderedCountChurchZeroTestFaithful
    (program : Program)
    (sourcePhase trueResultPhase falseResultPhase : CountNetPhase)
    (encode : Nat → ArtifactSupplyVector) : Prop :=
  trueResultPhase ≠ falseResultPhase ∧
    ArtifactSupplyLE (encode 0) (encode 1) ∧
    CountNetPhaseReachable program sourcePhase trueResultPhase (encode 0) ∧
    ¬ CountNetPhaseReachable program sourcePhase trueResultPhase (encode 1) ∧
    CountNetPhaseReachable program sourcePhase falseResultPhase (encode 1) ∧
    ¬ CountNetPhaseReachable program sourcePhase falseResultPhase (encode 0)

/--
No encoding in the ordered count-vector class can preserve both Church
zero-test outcomes using distinct fixed result phases and finite reachability.
This includes arbitrary multi-place encodings, not only unary or affine
representations.
-/
theorem churchZeroTest_orderedCountEncoding_impossible
    (program : Program)
    (sourcePhase trueResultPhase falseResultPhase : CountNetPhase)
    (encode : Nat → ArtifactSupplyVector) :
    ¬ OrderedCountChurchZeroTestFaithful
      program sourcePhase trueResultPhase falseResultPhase encode := by
  intro faithful
  rcases faithful with
    ⟨resultPhasesDistinct, zeroBelowOne, zeroIsTrue, oneIsNotTrue,
      oneIsFalse, zeroIsNotFalse⟩
  exact oneIsNotTrue
    (CountNetPhaseReachable.monotone
      program sourcePhase trueResultPhase
      (encode 0) (encode 1) zeroBelowOne zeroIsTrue)

end Tect.Universality
