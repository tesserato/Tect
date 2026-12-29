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

end Tect.Universality
