import LambdaCalculus.LambdaCalculus

namespace Tect.Universality

open LambdaTerm

/--
Renaming the occurrences bound by an enclosing abstraction removes the old
name from the body's free-variable list when the replacement name differs.
-/
private theorem oldName_not_free_after_renameBound
    (oldName newName : Nat) (different : oldName ≠ newName)
    (term : LambdaTerm) :
    oldName ∉ freeVariables (renameBound oldName newName term) := by
  induction term with
  | var candidate =>
      by_cases matches : candidate = oldName
      · subst candidate
        simp [renameBound, freeVariables, different]
      · have oldDifferent : oldName ≠ candidate :=
          fun equality => matches equality.symm
        simp [renameBound, freeVariables, matches, oldDifferent]
  | lam parameter body ih =>
      by_cases shadows : parameter = oldName
      · simp [renameBound, shadows, freeVariables]
      · simp [renameBound, shadows, freeVariables, ih]
  | app function argument ihFunction ihArgument =>
      simp [renameBound, freeVariables, ihFunction, ihArgument]

/--
Every free variable after renaming is either free in the original term or
is the new name introduced by the renaming.
-/
private theorem freeVariables_renameBound_subset
    (oldName newName : Nat) (different : oldName ≠ newName)
    (term : LambdaTerm) (variable : Nat)
    (member :
      variable ∈ freeVariables (renameBound oldName newName term)) :
    variable ∈ freeVariables term ∨ variable = newName := by
  induction term with
  | var current =>
      by_cases matches : current = oldName
      · subst current
        right
        simpa [renameBound, freeVariables] using member
      · left
        simpa [renameBound, freeVariables, matches] using member
  | lam parameter body ih =>
      by_cases shadows : parameter = oldName
      · left
        simpa [renameBound, shadows, freeVariables] using member
      · have filteredMember :
            variable ∈
              (freeVariables (renameBound oldName newName body)).filter
                (fun name => name != parameter) := by
          simpa [renameBound, shadows, freeVariables] using member
        rcases List.mem_filter.mp filteredMember with
          ⟨notParameter, bodyMember⟩
        rcases ih variable bodyMember with inBody | isNew
        · left
          simpa [freeVariables, notParameter] using inBody
        · exact Or.inr isNew
  | app function argument ihFunction ihArgument =>
      have appMember :
          variable ∈
            freeVariables (renameBound oldName newName function) ++
              freeVariables (renameBound oldName newName argument) := by
        simpa [renameBound, freeVariables] using member
      rcases List.mem_append.mp appMember with functionMember | argumentMember
      · rcases ihFunction variable functionMember with inFunction | isNew
        · exact Or.inl (List.mem_append.mpr (Or.inl inFunction))
        · exact Or.inr isNew
      · rcases ihArgument variable argumentMember with inArgument | isNew
        · exact Or.inl (List.mem_append.mpr (Or.inr inArgument))
        · exact Or.inr isNew

/--
Capture-avoiding substitution cannot introduce a free variable that occurs
in neither the original term nor the replacement.

In the alpha-renaming branch, the temporary fresh binder name is removed by
the enclosing abstraction; the two helper lemmas make that fact explicit.
-/
theorem substitute_free_variables_subset
    (name : Nat) (replacement term : LambdaTerm) (variable : Nat)
    (member :
      variable ∈ freeVariables (substitute name replacement term)) :
    variable ∈ freeVariables term ∨
      variable ∈ freeVariables replacement := by
  induction term generalizing name replacement variable with
  | var current =>
      by_cases matches : current = name
      · subst current
        exact Or.inr (by simpa [substitute, freeVariables] using member)
      · exact Or.inl (by
          simpa [substitute, freeVariables, matches] using member)
  | app function argument ihFunction ihArgument =>
      have appMember :
          variable ∈
            freeVariables (substitute name replacement function) ++
              freeVariables (substitute name replacement argument) := by
        simpa [substitute, freeVariables] using member
      rcases List.mem_append.mp appMember with
        functionMember | argumentMember
      · rcases ihFunction name replacement variable functionMember with
          inFunction | inReplacement
        · exact Or.inl (List.mem_append.mpr (Or.inl inFunction))
        · exact Or.inr inReplacement
      · rcases ihArgument name replacement variable argumentMember with
          inArgument | inReplacement
        · exact Or.inl (List.mem_append.mpr (Or.inr inArgument))
        · exact Or.inr inReplacement
  | lam parameter body ihBody =>
      by_cases shadows : parameter = name
      · exact Or.inl (by
          simpa [substitute, shadows] using member)
      · by_cases targetOccurs : name ∈ freeVariables body
        · by_cases captures : parameter ∈ freeVariables replacement
          · let fresh :=
              freshSubstitutionName name replacement parameter body
            have freshNotNames :=
              freshSubstitutionName_is_fresh
                name replacement parameter body
            have freshNeParameter : fresh ≠ parameter := by
              intro equality
              apply freshNotNames
              simp [fresh, equality]
            have freshNeName : fresh ≠ name := by
              intro equality
              apply freshNotNames
              simp [fresh, equality]
            have outerMember :
                variable ∈
                  (freeVariables
                    (substitute name replacement
                      (renameBound parameter fresh body))).filter
                    (fun candidate => candidate != fresh) := by
              simpa [substitute, shadows, targetOccurs, captures, fresh,
                freeVariables] using member
            rcases List.mem_filter.mp outerMember with
              ⟨notFresh, renamedMember⟩
            have variableNeFresh : variable ≠ fresh := by
              simpa using notFresh
            rcases ihBody name replacement variable renamedMember with
              inRenamed | inReplacement
            · rcases freeVariables_renameBound_subset
                  parameter fresh (Ne.symm freshNeParameter)
                  body variable inRenamed with
                | inBody =>
                    have variableNeParameter : variable ≠ parameter := by
                      intro equality
                      subst variable
                      exact oldName_not_free_after_renameBound
                        parameter fresh (Ne.symm freshNeParameter)
                        body inRenamed
                    exact Or.inl
                      (List.mem_filter.mpr
                        ⟨by simpa using variableNeParameter, inBody⟩)
                | isFresh =>
                    exact False.elim (variableNeFresh isFresh)
            · exact Or.inr inReplacement
          · have outerMember :
                variable ∈
                  (freeVariables (substitute name replacement body)).filter
                    (fun candidate => candidate != parameter) := by
              simpa [substitute, shadows, targetOccurs, captures,
                freeVariables] using member
            rcases List.mem_filter.mp outerMember with
              ⟨notParameter, bodyMember⟩
            rcases ihBody name replacement variable bodyMember with
              inBody | inReplacement
            · exact Or.inl
                (List.mem_filter.mpr ⟨notParameter, inBody⟩)
            · exact Or.inr inReplacement
        · exact Or.inl (by
            simpa [substitute, shadows, targetOccurs] using member)

end Tect.Universality
