import LambdaCalculus.SubstitutionAlphaSourceCompatibility

namespace Tect.Universality

/--
Composition of two substitutions for the same free variable on alpha terms.
Unlike named-term structural equality, this law requires no freshness
conditions because bound variables are represented by indices.
-/
theorem alphaSubstitute_same_variable_composition
    (name : Nat) (first second : AlphaTerm) (term : AlphaTerm) :
    alphaSubstitute name second (alphaSubstitute name first term) =
      alphaSubstitute name (alphaSubstitute name second first) term := by
  induction term with
  | bound index =>
      rfl
  | free candidate =>
      by_cases matches : candidate = name <;>
        simp [alphaSubstitute, matches]
  | lam body inductionHypothesis =>
      simp [alphaSubstitute, inductionHypothesis]
  | app function argument functionHypothesis argumentHypothesis =>
      simp [alphaSubstitute, functionHypothesis, argumentHypothesis]

/--
Same-variable substitution composition for named lambda terms, modulo
alpha-equivalence and without binder-freshness side conditions.
-/
theorem substitute_same_variable_composition_alpha
    (name : Nat) (first second term : LambdaTerm) :
    AlphaEquivalent
      (substitute name second (substitute name first term))
      (substitute name (substitute name second first) term) := by
  change
    alphaNormalize [] (substitute name second (substitute name first term)) =
      alphaNormalize [] (substitute name (substitute name second first) term)
  rw [alphaNormalize_substitute_under_environment
    name second (substitute name first term) [] (by simp) (by simp)]
  rw [alphaNormalize_substitute_under_environment
    name first term [] (by simp) (by simp)]
  rw [alphaNormalize_substitute_under_environment
    name (substitute name second first) term [] (by simp) (by simp)]
  rw [alphaNormalize_substitute_under_environment
    name second first [] (by simp) (by simp)]
  exact alphaSubstitute_same_variable_composition
    name (alphaNormalize [] first) (alphaNormalize [] second)
    (alphaNormalize [] term)

/--
Composition of substitutions for distinct free variables on alpha terms.
The only side condition is the standard one: the second variable must not
occur free in the first replacement.
-/
theorem alphaSubstitute_distinct_variable_composition
    (firstName secondName : Nat)
    (firstReplacement secondReplacement term : AlphaTerm)
    (namesDifferent : firstName ≠ secondName)
    (secondNameNotFreeInFirstReplacement :
      secondName ∉ alphaFreeVariables firstReplacement) :
    alphaSubstitute firstName firstReplacement
        (alphaSubstitute secondName secondReplacement term) =
      alphaSubstitute secondName
        (alphaSubstitute firstName firstReplacement secondReplacement)
        (alphaSubstitute firstName firstReplacement term) := by
  induction term with
  | bound index =>
      rfl
  | free candidate =>
      by_cases isFirst : candidate = firstName
      · subst candidate
        have replacementNoop :=
          alphaSubstitute_noop secondName
            (alphaSubstitute firstName firstReplacement secondReplacement)
            firstReplacement secondNameNotFreeInFirstReplacement
        simp [alphaSubstitute, namesDifferent, replacementNoop]
      · by_cases isSecond : candidate = secondName
        · subst candidate
          simp [alphaSubstitute, namesDifferent]
        · simp [alphaSubstitute, isFirst, isSecond]
  | lam body inductionHypothesis =>
      simp [alphaSubstitute, inductionHypothesis]
  | app function argument functionHypothesis argumentHypothesis =>
      simp [alphaSubstitute, functionHypothesis, argumentHypothesis]

/--
The standard distinct-variable substitution-composition law for named
lambda terms, modulo alpha-equivalence. It requires only distinct variables
and that the second variable is not free in the first replacement; the
freshness restrictions needed for structural equality are unnecessary.
-/
theorem substitute_distinct_variable_composition_alpha
    (firstName secondName : Nat)
    (firstReplacement secondReplacement term : LambdaTerm)
    (namesDifferent : firstName ≠ secondName)
    (secondNameNotFreeInFirstReplacement :
      secondName ∉ freeVariables firstReplacement) :
    AlphaEquivalent
      (substitute firstName firstReplacement
        (substitute secondName secondReplacement term))
      (substitute secondName
        (substitute firstName firstReplacement secondReplacement)
        (substitute firstName firstReplacement term)) := by
  change
    alphaNormalize []
      (substitute firstName firstReplacement
        (substitute secondName secondReplacement term)) =
    alphaNormalize []
      (substitute secondName
        (substitute firstName firstReplacement secondReplacement)
        (substitute firstName firstReplacement term))
  rw [alphaNormalize_substitute_under_environment
    firstName firstReplacement
      (substitute secondName secondReplacement term) [] (by simp) (by simp)]
  rw [alphaNormalize_substitute_under_environment
    secondName secondReplacement term [] (by simp) (by simp)]
  rw [alphaNormalize_substitute_under_environment
    secondName
      (substitute firstName firstReplacement secondReplacement)
      (substitute firstName firstReplacement term) [] (by simp) (by simp)]
  rw [alphaNormalize_substitute_under_environment
    firstName firstReplacement term [] (by simp) (by simp)]
  rw [alphaNormalize_substitute_under_environment
    firstName firstReplacement secondReplacement [] (by simp) (by simp)]
  have notFreeNormalized :
      secondName ∉
        alphaFreeVariables (alphaNormalize [] firstReplacement) := by
    rw [alphaFreeVariables_normalize_empty]
    exact secondNameNotFreeInFirstReplacement
  exact alphaSubstitute_distinct_variable_composition
    firstName secondName
    (alphaNormalize [] firstReplacement)
    (alphaNormalize [] secondReplacement)
    (alphaNormalize [] term)
    namesDifferent notFreeNormalized

end Tect.Universality
