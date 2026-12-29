import LambdaCalculus.SubstitutionLaws

namespace Tect.Universality

open LambdaTerm

/--
A replacement is binder-safe for a term when none of the term's names,
including binder names, occurs free in the replacement. This deliberately
strong condition lets the named substitution equations be stated as
structural equalities rather than equalities modulo alpha-renaming.
-/
def BinderSafeReplacement (term replacement : LambdaTerm) : Prop :=
  ∀ name, name ∈ allNames term → name ∉ freeVariables replacement

private theorem binderSafeReplacement_body
    {parameter : Nat} {body replacement : LambdaTerm}
    (safe : BinderSafeReplacement (.lam parameter body) replacement) :
    BinderSafeReplacement body replacement := by
  intro name member
  apply safe name
  exact List.mem_cons_of_mem parameter member

private theorem binder_not_free_in_composed_replacement
    (name binder : Nat) (first second : LambdaTerm)
    (firstSafe : binder ∉ freeVariables first)
    (secondSafe : binder ∉ freeVariables second) :
    binder ∉ freeVariables (substitute name second first) := by
  intro member
  rcases (substitute_free_variables_iff
      name second first binder).mp member with
    | inl ⟨inFirst, _⟩ =>
        exact firstSafe inFirst
    | inr ⟨inSecond, _⟩ =>
        exact secondSafe inSecond

/--
Composition of two substitutions for the same variable.

The side conditions ensure that neither replacement can be captured by a
binder in the original term. Under this deliberately conservative freshness
condition, the equation holds as structural equality, not merely
alpha-equivalence.
-/
theorem substitute_same_variable_composition
    (name : Nat) (first second term : LambdaTerm)
    (firstSafe : BinderSafeReplacement term first)
    (secondSafe : BinderSafeReplacement term second) :
    substitute name second (substitute name first term) =
      substitute name (substitute name second first) term := by
  induction term with
  | var candidate =>
      by_cases matches : candidate = name
      · subst candidate
        simp [substitute]
      · simp [substitute, matches]
  | app function argument ihFunction ihArgument =>
      have firstSafeFunction : BinderSafeReplacement function first := by
        intro variable member
        apply firstSafe variable
        exact List.mem_append.mpr (Or.inl member)
      have secondSafeFunction : BinderSafeReplacement function second := by
        intro variable member
        apply secondSafe variable
        exact List.mem_append.mpr (Or.inl member)
      have firstSafeArgument : BinderSafeReplacement argument first := by
        intro variable member
        apply firstSafe variable
        exact List.mem_append.mpr (Or.inr member)
      have secondSafeArgument : BinderSafeReplacement argument second := by
        intro variable member
        apply secondSafe variable
        exact List.mem_append.mpr (Or.inr member)
      simp [substitute, ihFunction firstSafeFunction secondSafeFunction,
        ihArgument firstSafeArgument secondSafeArgument]
  | lam binder body ih =>
      by_cases shadows : binder = name
      · simp [substitute, shadows]
      · have binderMember : binder ∈ allNames (.lam binder body) := by
          simp [allNames]
        have binderNotFirst : binder ∉ freeVariables first :=
          firstSafe binder binderMember
        have binderNotSecond : binder ∉ freeVariables second :=
          secondSafe binder binderMember
        have binderNotComposed :=
          binder_not_free_in_composed_replacement
            name binder first second binderNotFirst binderNotSecond
        have firstSafeBody :=
          binderSafeReplacement_body
            (parameter := binder) (body := body) firstSafe
        have secondSafeBody :=
          binderSafeReplacement_body
            (parameter := binder) (body := body) secondSafe
        by_cases targetOccurs : name ∈ freeVariables body
        · by_cases targetRemains :
              name ∈ freeVariables (substitute name first body)
          · simp [substitute, shadows, targetOccurs, targetRemains,
              binderNotFirst, binderNotSecond, binderNotComposed,
              ih firstSafeBody secondSafeBody]
          · have secondIsNoop :
                substitute name second (substitute name first body) =
                  substitute name first body :=
              substitute_noop_when_variable_not_free
                name second (substitute name first body) targetRemains
            simp [substitute, shadows, targetOccurs, targetRemains,
              binderNotFirst, binderNotSecond, binderNotComposed,
              secondIsNoop,
              ih firstSafeBody secondSafeBody]
        · have firstIsNoop :
              substitute name first body = body :=
            substitute_noop_when_variable_not_free
              name first body targetOccurs
          have composedIsNoop :
              substitute name (substitute name second first) body = body :=
            substitute_noop_when_variable_not_free
              name (substitute name second first) body targetOccurs
          simp [substitute, shadows, targetOccurs,
            binderNotFirst, binderNotSecond, binderNotComposed,
            firstIsNoop, composedIsNoop]

/--
Composition of substitutions for distinct variables.

The right-hand substitution is adjusted by applying the first substitution
to its replacement. The side condition that the second variable is not free
in the first replacement is the standard condition needed for the law.
Binder freshness is stated explicitly so the equation is structural equality;
without it, the corresponding theorem must be phrased modulo
alpha-equivalence.
-/
theorem substitute_distinct_variable_composition
    (firstName secondName : Nat)
    (firstReplacement secondReplacement term : LambdaTerm)
    (namesDifferent : firstName ≠ secondName)
    (secondNameNotFreeInFirstReplacement :
      secondName ∉ freeVariables firstReplacement)
    (firstSafe : BinderSafeReplacement term firstReplacement)
    (secondSafe : BinderSafeReplacement term secondReplacement) :
    substitute firstName firstReplacement
        (substitute secondName secondReplacement term) =
      substitute secondName
        (substitute firstName firstReplacement secondReplacement)
        (substitute firstName firstReplacement term) := by
  induction term with
  | var candidate =>
      by_cases isFirst : candidate = firstName
      · subst candidate
        have outerIsNoop :
            substitute secondName
              (substitute firstName firstReplacement secondReplacement)
              firstReplacement = firstReplacement :=
          substitute_noop_when_variable_not_free
            secondName
            (substitute firstName firstReplacement secondReplacement)
            firstReplacement secondNameNotFreeInFirstReplacement
        simp [substitute, namesDifferent, outerIsNoop]
      · by_cases isSecond : candidate = secondName
        · subst candidate
          simp [substitute, namesDifferent]
        · simp [substitute, isFirst, isSecond]
  | app function argument ihFunction ihArgument =>
      have firstSafeFunction : BinderSafeReplacement function firstReplacement := by
        intro variable member
        apply firstSafe variable
        exact List.mem_append.mpr (Or.inl member)
      have secondSafeFunction : BinderSafeReplacement function secondReplacement := by
        intro variable member
        apply secondSafe variable
        exact List.mem_append.mpr (Or.inl member)
      have firstSafeArgument : BinderSafeReplacement argument firstReplacement := by
        intro variable member
        apply firstSafe variable
        exact List.mem_append.mpr (Or.inr member)
      have secondSafeArgument : BinderSafeReplacement argument secondReplacement := by
        intro variable member
        apply secondSafe variable
        exact List.mem_append.mpr (Or.inr member)
      simp [substitute,
        ihFunction namesDifferent secondNameNotFreeInFirstReplacement
          firstSafeFunction secondSafeFunction,
        ihArgument namesDifferent secondNameNotFreeInFirstReplacement
          firstSafeArgument secondSafeArgument]
  | lam binder body ih =>
      by_cases isFirstBinder : binder = firstName
      · subst binder
        have binderNotSecondReplacement :
            firstName ∉ freeVariables secondReplacement :=
          secondSafe firstName (by simp [allNames])
        have composedReplacementIsSecond :
            substitute firstName firstReplacement secondReplacement =
              secondReplacement :=
          substitute_noop_when_variable_not_free
            firstName firstReplacement secondReplacement
            binderNotSecondReplacement
        simp [substitute, namesDifferent, binderNotSecondReplacement,
          composedReplacementIsSecond]
      · by_cases isSecondBinder : binder = secondName
        · subst binder
          have binderNotFirstReplacement :
              secondName ∉ freeVariables firstReplacement :=
            secondNameNotFreeInFirstReplacement
          have firstSafeBody :=
            binderSafeReplacement_body
              (parameter := secondName) (body := body) firstSafe
          have secondSafeBody :=
            binderSafeReplacement_body
              (parameter := secondName) (body := body) secondSafe
          simp [substitute, namesDifferent, binderNotFirstReplacement,
            ih namesDifferent secondNameNotFreeInFirstReplacement
              firstSafeBody secondSafeBody]
        · have binderMember : binder ∈ allNames (.lam binder body) := by
            simp [allNames]
          have binderNotFirst :
              binder ∉ freeVariables firstReplacement :=
            firstSafe binder binderMember
          have binderNotSecond :
              binder ∉ freeVariables secondReplacement :=
            secondSafe binder binderMember
          have binderNotComposed :=
            binder_not_free_in_composed_replacement
              firstName binder firstReplacement secondReplacement
              binderNotFirst binderNotSecond
          have firstSafeBody :=
            binderSafeReplacement_body
              (parameter := binder) (body := body) firstSafe
          have secondSafeBody :=
            binderSafeReplacement_body
              (parameter := binder) (body := body) secondSafe
          simp [substitute, isFirstBinder, isSecondBinder,
            namesDifferent, binderNotFirst, binderNotSecond,
            binderNotComposed,
            ih namesDifferent secondNameNotFreeInFirstReplacement
              firstSafeBody secondSafeBody]


end Tect.Universality
