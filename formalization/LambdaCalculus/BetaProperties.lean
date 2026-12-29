import LambdaCalculus.SubstitutionLaws

namespace Tect.Universality

open LambdaTerm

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
A compatible beta-reduction step cannot introduce a free variable name that
was absent from the source term's syntax. Bound names are included in
`allNames`, so this is deliberately weaker than free-variable preservation.
-/
theorem Beta.freeVariables_mem_source_allNames
    {source target : LambdaTerm} (reduction : Beta source target)
    (variable : Nat)
    (member : variable ∈ freeVariables target) :
    variable ∈ allNames source := by
  induction reduction generalizing variable with
  | contract =>
      rcases substitute_free_variables_subset
          parameter argument body variable member with
        ⟨inBody, _⟩ | inArgument
      · change variable ∈
          (parameter :: allNames body) ++ allNames argument
        exact List.mem_append.mpr
          (Or.inl (List.mem_cons_of_mem parameter
            (freeVariables_mem_allNames body variable inBody)))
      · change variable ∈
          (parameter :: allNames body) ++ allNames argument
        exact List.mem_append.mpr
          (Or.inr (freeVariables_mem_allNames argument variable inArgument))
  | applicationFunction inner inductionHypothesis =>
      have appMember :
          variable ∈ freeVariables function' ++ freeVariables argument := by
        simpa [freeVariables] using member
      rcases List.mem_append.mp appMember with
        functionMember | argumentMember
      · change variable ∈ allNames function ++ allNames argument
        exact List.mem_append.mpr
          (Or.inl (inductionHypothesis variable functionMember))
      · change variable ∈ allNames function ++ allNames argument
        exact List.mem_append.mpr
          (Or.inr (freeVariables_mem_allNames argument variable argumentMember))
  | applicationArgument inner inductionHypothesis =>
      have appMember :
          variable ∈ freeVariables function ++ freeVariables argument' := by
        simpa [freeVariables] using member
      rcases List.mem_append.mp appMember with
        functionMember | argumentMember
      · change variable ∈ allNames function ++ allNames argument
        exact List.mem_append.mpr
          (Or.inl (freeVariables_mem_allNames function variable functionMember))
      · change variable ∈ allNames function ++ allNames argument
        exact List.mem_append.mpr
          (Or.inr (inductionHypothesis variable argumentMember))
  | abstraction inner inductionHypothesis =>
      have bodyMember :
          variable ∈ (freeVariables body').filter
            (fun name => name != parameter) := by
        simpa [freeVariables] using member
      rcases List.mem_filter.mp bodyMember with
        ⟨_, innerMember⟩
      change variable ∈ parameter :: allNames body
      exact List.mem_cons_of_mem parameter
        (inductionHypothesis variable innerMember)

/--
Compatible beta reduction cannot introduce a free variable that was not
already free in the source term. The root contraction case uses the exact
free-variable equation for capture-avoiding substitution.
-/
theorem Beta.freeVariables_subset
    {source target : LambdaTerm} (reduction : Beta source target)
    (variable : Nat)
    (member : variable ∈ freeVariables target) :
    variable ∈ freeVariables source := by
  induction reduction generalizing variable with
  | contract =>
      change variable ∈
        freeVariables (.lam parameter body) ++ freeVariables argument at member
      rcases (substitute_free_variables_iff
          parameter argument body variable).mp member with
        | inl ⟨bodyMember, variableNeParameter⟩ =>
            have lambdaMember :
                variable ∈ freeVariables (.lam parameter body) :=
              List.mem_filter.mpr
                ⟨by simpa using variableNeParameter, bodyMember⟩
            exact List.mem_append.mpr (Or.inl lambdaMember)
        | inr ⟨argumentMember, _⟩ =>
            exact List.mem_append.mpr (Or.inr argumentMember)
  | applicationFunction inner inductionHypothesis =>
      change variable ∈
        freeVariables function' ++ freeVariables argument at member
      rcases List.mem_append.mp member with
        functionMember | argumentMember
      · change variable ∈ freeVariables function ++ freeVariables argument
        exact List.mem_append.mpr
          (Or.inl (inductionHypothesis variable functionMember))
      · change variable ∈ freeVariables function ++ freeVariables argument
        exact List.mem_append.mpr (Or.inr argumentMember)
  | applicationArgument inner inductionHypothesis =>
      change variable ∈
        freeVariables function ++ freeVariables argument' at member
      rcases List.mem_append.mp member with
        functionMember | argumentMember
      · change variable ∈ freeVariables function ++ freeVariables argument
        exact List.mem_append.mpr (Or.inl functionMember)
      · change variable ∈ freeVariables function ++ freeVariables argument
        exact List.mem_append.mpr
          (Or.inr (inductionHypothesis variable argumentMember))
  | abstraction inner inductionHypothesis =>
      have bodyMember :
          variable ∈ (freeVariables body').filter
            (fun name => name != parameter) := by
        simpa [freeVariables] using member
      rcases List.mem_filter.mp bodyMember with
        ⟨notParameter, innerMember⟩
      exact List.mem_filter.mpr
        ⟨notParameter, inductionHypothesis variable innerMember⟩

end Tect.Universality
