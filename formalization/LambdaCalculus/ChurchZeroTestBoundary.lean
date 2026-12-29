import LambdaCalculus.BetaAlphaCompatibility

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

end Tect.Universality
