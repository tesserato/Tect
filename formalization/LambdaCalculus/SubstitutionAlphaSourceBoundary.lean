import LambdaCalculus.SubstitutionAlphaCompatibility

namespace Tect.Universality

/-- Binder safety is inherited by every syntactic subterm. -/
private theorem binderSafeReplacement_subterm
    {term replacement : LambdaTerm}
    (safe : BinderSafeReplacement term replacement)
    {subterm : LambdaTerm}
    (namesIncluded : ∀ name, name ∈ allNames subterm →
      name ∈ allNames term) :
    BinderSafeReplacement subterm replacement := by
  intro name member
  exact safe name (namesIncluded name member)

/--
Renaming a bound variable does not change whether a distinct, unrelated
variable is free in the term.
-/
private theorem freeVariable_mem_renameBound_iff
    (oldName newName variable : Nat) (term : LambdaTerm)
    (variableNeOld : variable ≠ oldName)
    (variableNeNew : variable ≠ newName) :
    variable ∈ freeVariables (renameBound oldName newName term) ↔
      variable ∈ freeVariables term := by
  induction term with
  | var candidate =>
      by_cases candidateIsOld : candidate = oldName
      · subst candidate
        simp [renameBound, freeVariables, variableNeOld]
      · simp [renameBound, freeVariables, candidateIsOld]
  | lam parameter body ih =>
      by_cases parameterIsOld : parameter = oldName
      · simp [renameBound, parameterIsOld, freeVariables]
      · simp [renameBound, parameterIsOld, freeVariables,
          ih variableNeOld variableNeNew]
  | app function argument ihFunction ihArgument =>
      simp [renameBound, freeVariables,
        ihFunction variableNeOld variableNeNew,
        ihArgument variableNeOld variableNeNew]

/-- Renaming has no effect when the renamed name is not free. -/
private theorem renameBound_eq_of_not_free
    (oldName newName : Nat) (term : LambdaTerm)
    (notFree : oldName ∉ freeVariables term) :
    renameBound oldName newName term = term := by
  induction term with
  | var candidate =>
      by_cases matches : candidate = oldName
      · subst candidate
        exact False.elim (notFree (by simp [freeVariables]))
      · simp [renameBound, matches]
  | lam parameter body ih =>
      by_cases shadows : parameter = oldName
      · simp [renameBound, shadows]
      · have bodyNotFree : oldName ∉ freeVariables body := by
          intro member
          apply notFree
          simp [freeVariables, shadows, member]
        simp [renameBound, shadows, ih bodyNotFree]
  | app function argument ihFunction ihArgument =>
      have functionNotFree : oldName ∉ freeVariables function := by
        intro member
        apply notFree
        simp [freeVariables, member]
      have argumentNotFree : oldName ∉ freeVariables argument := by
        intro member
        apply notFree
        simp [freeVariables, member]
      simp [renameBound, ihFunction functionNotFree,
        ihArgument argumentNotFree]

/--
If the replacement is fresh for every binder in a term, substitution does
not introduce new binder names: all names in the result come from the
original term or the replacement.
-/
theorem allNames_substitute_subset_of_binder_safe
    (name : Nat) (replacement term : LambdaTerm)
    (safe : BinderSafeReplacement term replacement)
    (variable : Nat)
    (member :
      variable ∈ allNames (substitute name replacement term)) :
    variable ∈ allNames term ∨
      variable ∈ allNames replacement := by
  induction term with
  | var candidate =>
      by_cases matches : candidate = name
      · subst candidate
        exact Or.inr (by simpa [substitute, allNames] using member)
      · exact Or.inl (by
          simpa [substitute, allNames, matches] using member)
  | app function argument ihFunction ihArgument =>
      have appMember :
          variable ∈
            allNames (substitute name replacement function) ++
              allNames (substitute name replacement argument) := by
        simpa [substitute, allNames] using member
      rcases List.mem_append.mp appMember with
        functionMember | argumentMember
      · rcases ihFunction
            (binderSafeReplacement_subterm safe
              (fun candidate mem =>
                List.mem_append.mpr (Or.inl mem)))
            variable functionMember with
          inFunction | inReplacement
        · exact Or.inl
            (List.mem_append.mpr (Or.inl inFunction))
        · exact Or.inr inReplacement
      · rcases ihArgument
            (binderSafeReplacement_subterm safe
              (fun candidate mem =>
                List.mem_append.mpr (Or.inr mem)))
            variable argumentMember with
          inArgument | inReplacement
        · exact Or.inl
            (List.mem_append.mpr (Or.inr inArgument))
        · exact Or.inr inReplacement
  | lam parameter body ih =>
      by_cases shadows : parameter = name
      · exact Or.inl (by
          simpa [substitute, shadows, allNames] using member)
      · have bodySafe :=
          binderSafeReplacement_subterm safe
            (fun candidate mem =>
              List.mem_cons_of_mem parameter mem)
        have parameterNotFree : parameter ∉ freeVariables replacement :=
          safe parameter (by simp [allNames])
        by_cases targetOccurs : name ∈ freeVariables body
        · have outputMember :
              variable ∈ parameter :: allNames
                (substitute name replacement body) := by
            simpa [substitute, shadows, targetOccurs,
              parameterNotFree, allNames] using member
          rcases List.mem_cons.mp outputMember with
            parameterMember | bodyMember
          · exact Or.inl (by simp [allNames, parameterMember])
          · rcases ih bodySafe variable bodyMember with
              inBody | inReplacement
            · exact Or.inl (List.mem_cons_of_mem parameter inBody)
            · exact Or.inr inReplacement
        · exact Or.inl (by
            simpa [substitute, shadows, targetOccurs, allNames] using member)

/--
Substitution commutes with renaming the occurrences bound by an enclosing
binder, provided the target and replacement cannot be captured by either
name and the replacement is fresh for binders inside the body.
-/
private theorem substitute_renameBound_commutes
    (name oldName newName : Nat) (replacement term : LambdaTerm)
    (nameNeOld : name ≠ oldName)
    (nameNeNew : name ≠ newName)
    (oldNotFree : oldName ∉ freeVariables replacement)
    (newNotFree : newName ∉ freeVariables replacement)
    (safe : BinderSafeReplacement term replacement) :
    substitute name replacement (renameBound oldName newName term) =
      renameBound oldName newName
        (substitute name replacement term) := by
  induction term with
  | var candidate =>
      by_cases candidateIsOld : candidate = oldName
      · subst candidate
        simp [renameBound, substitute, nameNeOld, nameNeNew]
      · by_cases candidateIsName : candidate = name
        · subst candidate
          simp [renameBound, substitute, nameNeOld, nameNeNew,
            renameBound_eq_of_not_free oldName newName
              replacement oldNotFree]
        · simp [renameBound, substitute, candidateIsOld, candidateIsName]
  | app function argument ihFunction ihArgument =>
      have functionSafe :=
        binderSafeReplacement_subterm safe
          (fun candidate mem =>
            List.mem_append.mpr (Or.inl mem))
      have argumentSafe :=
        binderSafeReplacement_subterm safe
          (fun candidate mem =>
            List.mem_append.mpr (Or.inr mem))
      simp [renameBound, substitute,
        ihFunction functionSafe, ihArgument argumentSafe]
  | lam parameter body ih =>
      by_cases parameterIsOld : parameter = oldName
      · subst parameter
        simp [renameBound, substitute, nameNeOld]
      · by_cases parameterIsName : parameter = name
        · subst parameter
          simp [renameBound, substitute, nameNeOld, nameNeNew]
        · have parameterNotFree :
              parameter ∉ freeVariables replacement :=
            safe parameter (by simp [allNames])
          have bodySafe :=
            binderSafeReplacement_subterm safe
              (fun candidate mem =>
                List.mem_cons_of_mem parameter mem)
          have targetEquivalent :=
            freeVariable_mem_renameBound_iff
              oldName newName name body nameNeOld nameNeNew
          by_cases targetOccurs : name ∈ freeVariables body
          · have targetOccursRenamed :
                name ∈ freeVariables (renameBound oldName newName body) :=
              targetEquivalent.mpr targetOccurs
            simp [renameBound, parameterIsOld, substitute,
              parameterIsName, parameterNotFree, targetOccurs,
              targetOccursRenamed, ih bodySafe]
          · have targetAbsentRenamed :
                name ∉ freeVariables (renameBound oldName newName body) :=
              fun member => targetOccurs (targetEquivalent.mp member)
            simp [renameBound, parameterIsOld, substitute,
              parameterIsName, parameterNotFree, targetOccurs,
              targetAbsentRenamed]

/--
Substitution preserves a fresh alpha-renaming of a binder when the
substitution variable is distinct from both binder names and the replacement
is safe for the original binder and all binders in the body.
-/
theorem substitute_preserves_fresh_binder_alpha_renaming
    (name oldName newName : Nat) (body replacement : LambdaTerm)
    (nameNeOld : name ≠ oldName)
    (nameNeNew : name ≠ newName)
    (newFresh :
      newName ∉ allNames body ++ allNames replacement ++ [name, oldName])
    (safe : BinderSafeReplacement (.lam oldName body) replacement) :
    AlphaEquivalent
      (substitute name replacement (.lam oldName body))
      (substitute name replacement
        (.lam newName (renameBound oldName newName body))) := by
  have oldNotFree : oldName ∉ freeVariables replacement :=
    safe oldName (by simp [allNames])
  have bodySafe :=
    binderSafeReplacement_subterm safe
      (fun candidate mem =>
        List.mem_cons_of_mem oldName mem)
  have newNotBody : newName ∉ allNames body := by
    intro member
    exact newFresh (List.mem_append.mpr (Or.inl member))
  have newNotReplacement : newName ∉ allNames replacement := by
    intro member
    exact newFresh
      (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl member))))
  have newNotFree : newName ∉ freeVariables replacement := by
    intro member
    exact newNotReplacement (freeVariables_mem_allNames replacement
      newName member)
  have newNotResult :
      newName ∉ allNames (substitute name replacement body) := by
    intro member
    rcases allNames_substitute_subset_of_binder_safe
        name replacement body bodySafe newName member with
      | inl inBody =>
          exact newNotBody inBody
      | inr inReplacement =>
          exact newNotReplacement inReplacement
  have leftDistribution :
      substitute name replacement (.lam oldName body) =
        .lam oldName (substitute name replacement body) := by
    by_cases targetOccurs : name ∈ freeVariables body
    · simp [substitute, nameNeOld, targetOccurs, oldNotFree]
    · have noOp :=
        substitute_noop_when_variable_not_free
          name replacement body targetOccurs
      simp [substitute, nameNeOld, targetOccurs, oldNotFree, noOp]
  have rightDistribution :
      substitute name replacement
          (.lam newName (renameBound oldName newName body)) =
        .lam newName
          (substitute name replacement (renameBound oldName newName body)) := by
    have targetEquivalent :=
      freeVariable_mem_renameBound_iff
        oldName newName name body nameNeOld nameNeNew
    by_cases targetOccurs : name ∈ freeVariables body
    · have targetOccursRenamed :
          name ∈ freeVariables (renameBound oldName newName body) :=
        targetEquivalent.mpr targetOccurs
      simp [substitute, nameNeNew, targetOccursRenamed, newNotFree]
    · have targetAbsentRenamed :
          name ∉ freeVariables (renameBound oldName newName body) :=
        fun member => targetOccurs (targetEquivalent.mp member)
      have noOp :=
        substitute_noop_when_variable_not_free
          name replacement (renameBound oldName newName body)
          targetAbsentRenamed
      simp [substitute, nameNeNew, targetAbsentRenamed,
        newNotFree, noOp]
  rw [leftDistribution, rightDistribution]
  have commutes :=
    substitute_renameBound_commutes
      name oldName newName replacement body
      nameNeOld nameNeNew oldNotFree newNotFree bodySafe
  rw [commutes]
  exact alpha_equivalent_rename_fresh_binder
    oldName newName (substitute name replacement body) newNotResult

end Tect.Universality
