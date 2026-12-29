import LambdaCalculus.SubstitutionComposition
import LambdaCalculus.AlphaEquivalenceContext

namespace Tect.Universality

/--
A replacement is binder-safe for each subterm of a lambda term whenever it
is binder-safe for the whole term.
-/
private theorem binderSafeReplacement_body
    {parameter : Nat} {body replacement : LambdaTerm}
    (safe : BinderSafeReplacement (.lam parameter body) replacement) :
    BinderSafeReplacement body replacement := by
  intro name member
  apply safe name
  exact List.mem_cons_of_mem parameter member

/--
Capture-avoiding substitution respects alpha-equivalence of its replacement
when neither replacement can be captured by a binder in the source term.

The freshness condition makes the substitution recurse structurally without
introducing a new binder renaming. The theorem is about replacement
compatibility; source-term alpha-renaming is addressed separately.
-/
theorem substitute_respects_alpha_equivalent_replacement
    (name : Nat) (term firstReplacement secondReplacement : LambdaTerm)
    (replacementsEquivalent :
      AlphaEquivalent firstReplacement secondReplacement)
    (firstSafe : BinderSafeReplacement term firstReplacement)
    (secondSafe : BinderSafeReplacement term secondReplacement) :
    AlphaEquivalent
      (substitute name firstReplacement term)
      (substitute name secondReplacement term) := by
  induction term with
  | var candidate =>
      by_cases matches : candidate = name
      · subst candidate
        simpa [substitute] using replacementsEquivalent
      · simp [substitute, matches]
  | app function argument ihFunction ihArgument =>
      have firstSafeFunction :
          BinderSafeReplacement function firstReplacement := by
        intro variable member
        apply firstSafe variable
        exact List.mem_append.mpr (Or.inl member)
      have secondSafeFunction :
          BinderSafeReplacement function secondReplacement := by
        intro variable member
        apply secondSafe variable
        exact List.mem_append.mpr (Or.inl member)
      have firstSafeArgument :
          BinderSafeReplacement argument firstReplacement := by
        intro variable member
        apply firstSafe variable
        exact List.mem_append.mpr (Or.inr member)
      have secondSafeArgument :
          BinderSafeReplacement argument secondReplacement := by
        intro variable member
        apply secondSafe variable
        exact List.mem_append.mpr (Or.inr member)
      exact AlphaEquivalent.application_congr
        (ihFunction replacementsEquivalent
          firstSafeFunction secondSafeFunction)
        (ihArgument replacementsEquivalent
          firstSafeArgument secondSafeArgument)
  | lam parameter body ih =>
      by_cases shadows : parameter = name
      · simp [substitute, shadows]
      · by_cases targetOccurs : name ∈ freeVariables body
        · have firstBinderSafe :
              parameter ∉ freeVariables firstReplacement :=
            firstSafe parameter (by simp [allNames])
          have secondBinderSafe :
              parameter ∉ freeVariables secondReplacement :=
            secondSafe parameter (by simp [allNames])
          have firstSafeBody :=
            binderSafeReplacement_body
              (parameter := parameter) (body := body) firstSafe
          have secondSafeBody :=
            binderSafeReplacement_body
              (parameter := parameter) (body := body) secondSafe
          have bodyEquivalent :=
            ih replacementsEquivalent firstSafeBody secondSafeBody
          simpa [substitute, shadows, targetOccurs,
            firstBinderSafe, secondBinderSafe] using
              AlphaEquivalent.abstraction_congr parameter bodyEquivalent
        · simp [substitute, shadows, targetOccurs]

end Tect.Universality
