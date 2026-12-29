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
Every free variable after capture-avoiding substitution either remains free
in the original term and is different from the substituted name, or occurs
free in the replacement. This is the standard free-variable containment
law for substitution.
-/
theorem substitute_free_variables_subset
    (name : Nat) (replacement term : LambdaTerm) (variable : Nat)
    (member :
      variable ∈ freeVariables (substitute name replacement term)) :
    (variable ∈ freeVariables term ∧ variable ≠ name) ∨
      variable ∈ freeVariables replacement := by
  induction term generalizing name replacement variable with
  | var current =>
      by_cases matches : current = name
      · subst current
        exact Or.inr (by simpa [substitute, freeVariables] using member)
      · apply Or.inl
        constructor
        · simpa [substitute, freeVariables, matches] using member
        · intro equality
          subst variable
          exact matches rfl
  | app function argument ihFunction ihArgument =>
      have appMember :
          variable ∈
            freeVariables (substitute name replacement function) ++
              freeVariables (substitute name replacement argument) := by
        simpa [substitute, freeVariables] using member
      rcases List.mem_append.mp appMember with
        functionMember | argumentMember
      · rcases ihFunction name replacement variable functionMember with
          ⟨inFunction, variableNeName⟩ | inReplacement
        · exact Or.inl
            ⟨List.mem_append.mpr (Or.inl inFunction), variableNeName⟩
        · exact Or.inr inReplacement
      · rcases ihArgument name replacement variable argumentMember with
          ⟨inArgument, variableNeName⟩ | inReplacement
        · exact Or.inl
            ⟨List.mem_append.mpr (Or.inr inArgument), variableNeName⟩
        · exact Or.inr inReplacement
  | lam parameter body ihBody =>
      by_cases shadows : parameter = name
      · apply Or.inl
        constructor
        · simpa [substitute, shadows] using member
        · intro equality
          subst variable
          have filteredMember :
              name ∈ (freeVariables body).filter
                (fun candidate => candidate != parameter) := by
            simpa [substitute, shadows, freeVariables] using member
          have notParameter := (List.mem_filter.mp filteredMember).1
          have different : name ≠ parameter := by
            simpa using notParameter
          exact different shadows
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
              ⟨inRenamed, variableNeName⟩ | inReplacement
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
                      ⟨List.mem_filter.mpr
                          ⟨by simpa using variableNeParameter, inBody⟩,
                        variableNeName⟩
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
              ⟨inBody, variableNeName⟩ | inReplacement
            · exact Or.inl
                ⟨List.mem_filter.mpr ⟨notParameter, inBody⟩,
                  variableNeName⟩
            · exact Or.inr inReplacement
        · apply Or.inl
          constructor
          · simpa [substitute, shadows, targetOccurs] using member
          · intro equality
            subst variable
            exact targetOccurs
              (by
                have filteredMember :
                    name ∈ (freeVariables body).filter
                      (fun candidate => candidate != parameter) := by
                  simpa [substitute, shadows, targetOccurs, freeVariables]
                    using member
                exact (List.mem_filter.mp filteredMember).2)

/-- Every free variable of a term occurs somewhere in its syntax. -/
private theorem freeVariables_mem_allNames
    (term : LambdaTerm) (variable : Nat)
    (member : variable ∈ freeVariables term) :
    variable ∈ allNames term := by
  induction term with
  | var name =>
      simpa [freeVariables, allNames] using member
  | lam parameter body ih =>
      have filteredMember :
          variable ∈ (freeVariables body).filter
            (fun name => name != parameter) := by
        simpa [freeVariables] using member
      rcases List.mem_filter.mp filteredMember with
        ⟨_, bodyMember⟩
      exact List.mem_cons_of_mem parameter (ih bodyMember)
  | app function argument ihFunction ihArgument =>
      have appMember :
          variable ∈ freeVariables function ++ freeVariables argument := by
        simpa [freeVariables] using member
      rcases List.mem_append.mp appMember with functionMember | argumentMember
      · exact List.mem_append.mpr
          (Or.inl (ihFunction variable functionMember))
      · exact List.mem_append.mpr
          (Or.inr (ihArgument variable argumentMember))

/--
Renaming a bound variable leaves every other free variable alone, provided
the queried variable is neither the old nor the new binder name.
-/
private theorem freeVariables_renameBound_preserves_other
    (oldName newName : Nat) (term : LambdaTerm) (variable : Nat)
    (member : variable ∈ freeVariables term)
    (variableNeOld : variable ≠ oldName)
    (variableNeNew : variable ≠ newName) :
    variable ∈ freeVariables (renameBound oldName newName term) := by
  induction term with
  | var current =>
      have currentEq : variable = current := by
        simpa [freeVariables] using member
      subst variable
      simp [renameBound, variableNeOld]
  | lam parameter body ih =>
      by_cases shadows : parameter = oldName
      · simpa [renameBound, shadows, freeVariables] using member
      · have filteredMember :
            variable ∈ (freeVariables body).filter
              (fun name => name != parameter) := by
          simpa [renameBound, shadows, freeVariables] using member
        rcases List.mem_filter.mp filteredMember with
          ⟨notParameter, bodyMember⟩
        exact List.mem_filter.mpr
          ⟨notParameter,
            ih variable bodyMember variableNeOld variableNeNew⟩
  | app function argument ihFunction ihArgument =>
      have appMember :
          variable ∈ freeVariables function ++ freeVariables argument := by
        simpa [freeVariables] using member
      rcases List.mem_append.mp appMember with functionMember | argumentMember
      · exact List.mem_append.mpr
          (Or.inl (ihFunction variable functionMember
            variableNeOld variableNeNew))
      · exact List.mem_append.mpr
          (Or.inr (ihArgument variable argumentMember
            variableNeOld variableNeNew))

/--
Every free variable that was already present in the term, other than the
substituted variable, remains free after capture-avoiding substitution.
-/
theorem substitute_preserves_other_free_variable
    (name : Nat) (replacement term : LambdaTerm) (variable : Nat)
    (member : variable ∈ freeVariables term)
    (variableNeName : variable ≠ name) :
    variable ∈ freeVariables (substitute name replacement term) := by
  induction term generalizing name replacement variable with
  | var current =>
      have currentEq : variable = current := by
        simpa [freeVariables] using member
      subst variable
      by_cases matches : current = name
      · exact False.elim (variableNeName matches)
      · simpa [substitute, matches, freeVariables]
  | app function argument ihFunction ihArgument =>
      have appMember :
          variable ∈ freeVariables function ++ freeVariables argument := by
        simpa [freeVariables] using member
      rcases List.mem_append.mp appMember with functionMember | argumentMember
      · exact List.mem_append.mpr
          (Or.inl (ihFunction name replacement variable
            functionMember variableNeName))
      · exact List.mem_append.mpr
          (Or.inr (ihArgument name replacement variable
            argumentMember variableNeName))
  | lam parameter body ihBody =>
      by_cases shadows : parameter = name
      · simpa [substitute, shadows] using member
      · by_cases targetOccurs : name ∈ freeVariables body
        · have filteredMember :
              variable ∈ (freeVariables body).filter
                (fun candidate => candidate != parameter) := by
            simpa [freeVariables] using member
          rcases List.mem_filter.mp filteredMember with
            ⟨notParameter, bodyMember⟩
          by_cases captures : parameter ∈ freeVariables replacement
          · let fresh :=
              freshSubstitutionName name replacement parameter body
            have freshNotNames :=
              freshSubstitutionName_is_fresh
                name replacement parameter body
            have variableNeParameter : variable ≠ parameter := by
              simpa using notParameter
            have variableNeFresh : variable ≠ fresh := by
              intro equality
              subst variable
              apply freshNotNames
              exact List.mem_append.mpr
                (Or.inl (freeVariables_mem_allNames body parameter
                  (by simpa using bodyMember)))
            have renamedVariable :=
              freeVariables_renameBound_preserves_other
                parameter fresh body variable bodyMember
                variableNeParameter variableNeFresh
            have targetNeParameter : name ≠ parameter := Ne.symm shadows
            have targetNeFresh : name ≠ fresh := by
              intro equality
              subst fresh
              apply freshNotNames
              simp
            have renamedTarget :=
              freeVariables_renameBound_preserves_other
                parameter fresh body name targetOccurs
                targetNeParameter targetNeFresh
            have substitutedMember :=
              ihBody name replacement variable renamedVariable variableNeName
            have outerMember :
                variable ∈
                  (freeVariables
                    (substitute name replacement
                      (renameBound parameter fresh body))).filter
                    (fun candidate => candidate != fresh) :=
              List.mem_filter.mpr
                ⟨by simpa using variableNeFresh, substitutedMember⟩
            simpa [substitute, shadows, targetOccurs, captures, fresh,
              freeVariables] using outerMember
          · have substitutedMember :=
              ihBody name replacement variable bodyMember variableNeName
            have outerMember :
                variable ∈
                  (freeVariables (substitute name replacement body)).filter
                    (fun candidate => candidate != parameter) :=
              List.mem_filter.mpr ⟨notParameter, substitutedMember⟩
            simpa [substitute, shadows, targetOccurs, captures,
              freeVariables] using outerMember
        · simpa [substitute, shadows, targetOccurs] using member

/--
When the substituted variable occurs free, every free variable of the
replacement appears free in the result. Capture-avoiding renaming ensures
that the enclosing binder cannot capture it.
-/
theorem substitute_includes_replacement_free_variable
    (name : Nat) (replacement term : LambdaTerm) (variable : Nat)
    (replacementMember : variable ∈ freeVariables replacement)
    (targetMember : name ∈ freeVariables term) :
    variable ∈ freeVariables (substitute name replacement term) := by
  induction term generalizing name replacement variable with
  | var current =>
      have currentEq : name = current := by
        simpa [freeVariables] using targetMember
      subst current
      simpa [substitute, freeVariables] using replacementMember
  | app function argument ihFunction ihArgument =>
      have appMember :
          name ∈ freeVariables function ++ freeVariables argument := by
        simpa [freeVariables] using targetMember
      rcases List.mem_append.mp appMember with functionMember | argumentMember
      · exact List.mem_append.mpr
          (Or.inl (ihFunction name replacement variable
            replacementMember functionMember))
      · exact List.mem_append.mpr
          (Or.inr (ihArgument name replacement variable
            replacementMember argumentMember))
  | lam parameter body ihBody =>
      by_cases shadows : parameter = name
      · have impossible :
            name ∈ (freeVariables body).filter
              (fun candidate => candidate != parameter) := by
          simpa [freeVariables] using targetMember
        have notParameter := (List.mem_filter.mp impossible).1
        have different : name ≠ parameter := by
          simpa using notParameter
        exact False.elim (different shadows)
      · have filteredTarget :
            name ∈ (freeVariables body).filter
              (fun candidate => candidate != parameter) := by
          simpa [freeVariables] using targetMember
        have targetBodyMember := (List.mem_filter.mp filteredTarget).2
        by_cases captures : parameter ∈ freeVariables replacement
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
          have freshNotReplacement : fresh ∉ freeVariables replacement := by
            intro member
            apply freshNotNames
            exact List.mem_append.mpr
              (Or.inr (List.mem_append.mpr
                (Or.inl (freeVariables_mem_allNames replacement fresh member))))
          have targetRenamed :=
            freeVariables_renameBound_preserves_other
              parameter fresh body name targetBodyMember
              (Ne.symm shadows) (Ne.symm freshNeName)
          have replacementInRenamed :=
            ihBody name replacement variable replacementMember targetRenamed
          have variableNeFresh : variable ≠ fresh := by
            intro equality
            subst variable
            exact freshNotReplacement replacementMember
          have outerMember :
              variable ∈
                (freeVariables
                  (substitute name replacement
                    (renameBound parameter fresh body))).filter
                  (fun candidate => candidate != fresh) :=
            List.mem_filter.mpr
              ⟨by simpa using variableNeFresh, replacementInRenamed⟩
          simpa [substitute, shadows, captures, fresh, freeVariables]
            using outerMember
        · have variableNeParameter : variable ≠ parameter := by
            intro equality
            subst variable
            exact captures replacementMember
          have replacementInBody :=
            ihBody name replacement variable replacementMember targetBodyMember
          have outerMember :
              variable ∈
                (freeVariables (substitute name replacement body)).filter
                  (fun candidate => candidate != parameter) :=
            List.mem_filter.mpr
              ⟨by simpa using variableNeParameter, replacementInBody⟩
          simpa [substitute, shadows, captures, freeVariables] using outerMember

/--
Exact free-variable characterization for capture-avoiding substitution.
The replacement contributes free variables precisely when the substituted
name occurs free in the original term.
-/
theorem substitute_free_variables_iff
    (name : Nat) (replacement term : LambdaTerm) (variable : Nat) :
    variable ∈ freeVariables (substitute name replacement term) ↔
      ((variable ∈ freeVariables term ∧ variable ≠ name) ∨
        (variable ∈ freeVariables replacement ∧
          name ∈ freeVariables term)) := by
  constructor
  · intro member
    rcases substitute_free_variables_subset
        name replacement term variable member with
      | inl originalMember =>
          exact Or.inl originalMember
      | inr replacementMember =>
          by_cases targetOccurs : name ∈ freeVariables term
          · exact Or.inr ⟨replacementMember, targetOccurs⟩
          · have unchanged :=
              substitute_noop_when_variable_not_free
                name replacement term targetOccurs
            have inOriginal : variable ∈ freeVariables term := by
              simpa [unchanged] using member
            have variableNeName : variable ≠ name := by
              intro equality
              subst variable
              exact targetOccurs inOriginal
            exact Or.inl ⟨inOriginal, variableNeName⟩
  · rintro (⟨originalMember, variableNeName⟩ |
      ⟨replacementMember, targetMember⟩)
    · exact substitute_preserves_other_free_variable
        name replacement term variable originalMember variableNeName
    · exact substitute_includes_replacement_free_variable
        name replacement term variable replacementMember targetMember


end Tect.Universality
