import LambdaCalculus.SubstitutionAlphaSourceBoundary

namespace Tect.Universality

/-- Capture-avoiding substitution on the free names of a de Bruijn term. -/
def alphaSubstitute (name : Nat) (replacement : AlphaTerm) : AlphaTerm → AlphaTerm
  | .bound index => .bound index
  | .free candidate =>
      if candidate == name then replacement else .free candidate
  | .lam body => .lam (alphaSubstitute name replacement body)
  | .app function argument =>
      .app (alphaSubstitute name replacement function)
        (alphaSubstitute name replacement argument)

private theorem boundIndex_isSome_iff_contains_local
    (name : Nat) (environment : List Nat) :
    (boundIndex? name environment).isSome = environment.contains name := by
  induction environment with
  | nil =>
      simp [boundIndex?]
  | cons parameter rest inductionHypothesis =>
      by_cases matches : name == parameter
      · simp [boundIndex?, matches]
      · simp [boundIndex?, matches, inductionHypothesis]

private theorem freeVariablesOutside_eq_filter_local
    (environment : List Nat) (term : LambdaTerm) :
    freeVariablesOutside environment term =
      (freeVariables term).filter
        (fun name => !(environment.contains name)) := by
  induction term generalizing environment with
  | var name =>
      simp [freeVariablesOutside, freeVariables]
  | lam parameter body inductionHypothesis =>
      simp [freeVariablesOutside, freeVariables, inductionHypothesis,
        List.filter_filter, List.contains_cons]
  | app function argument functionHypothesis argumentHypothesis =>
      simp [freeVariablesOutside, freeVariables,
        functionHypothesis, argumentHypothesis, List.filter_append]

private theorem alphaFreeVariables_alphaNormalize_local
    (environment : List Nat) (term : LambdaTerm) :
    alphaFreeVariables (alphaNormalize environment term) =
      freeVariablesOutside environment term := by
  induction term generalizing environment with
  | var name =>
      cases bound : boundIndex? name environment with
      | none =>
          have absent : environment.contains name = false := by
            simpa [bound] using
              (boundIndex_isSome_iff_contains_local name environment)
          simp [alphaNormalize, alphaFreeVariables,
            freeVariablesOutside, bound, absent]
      | some index =>
          have present : environment.contains name = true := by
            simpa [bound] using
              (boundIndex_isSome_iff_contains_local name environment)
          simp [alphaNormalize, alphaFreeVariables,
            freeVariablesOutside, bound, present]
  | lam parameter body inductionHypothesis =>
      simp [alphaNormalize, alphaFreeVariables,
        freeVariablesOutside, inductionHypothesis]
  | app function argument functionHypothesis argumentHypothesis =>
      simp [alphaNormalize, alphaFreeVariables, freeVariablesOutside,
        functionHypothesis, argumentHypothesis]

private theorem boundIndex_none_of_not_mem_local
    (name : Nat) (environment : List Nat)
    (notMember : name ∉ environment) :
    boundIndex? name environment = none := by
  cases bound : boundIndex? name environment with
  | none =>
      rfl
  | some index =>
      have contains : environment.contains name = true := by
        simpa [bound] using
          (boundIndex_isSome_iff_contains_local name environment)
      have member : name ∈ environment := by
        simpa using contains
      exact False.elim (notMember member)

private theorem rebaseAlpha_eq_self_of_free_names_absent
    (environment : List Nat) (depth : Nat) (term : AlphaTerm)
    (absent : ∀ name, name ∈ alphaFreeVariables term →
      name ∉ environment) :
    rebaseAlpha environment depth term = term := by
  induction term with
  | bound index =>
      rfl
  | free name =>
      have notMember : name ∉ environment :=
        absent name (by simp [alphaFreeVariables])
      have boundNone :=
        boundIndex_none_of_not_mem_local name environment notMember
      simp [rebaseAlpha, boundNone]
  | lam body inductionHypothesis =>
      have bodyAbsent : ∀ name, name ∈ alphaFreeVariables body →
          name ∉ environment := by
        intro name member
        exact absent name (by simpa [alphaFreeVariables] using member)
      simp [rebaseAlpha, inductionHypothesis bodyAbsent]
  | app function argument functionHypothesis argumentHypothesis =>
      have functionAbsent : ∀ name,
          name ∈ alphaFreeVariables function → name ∉ environment := by
        intro name member
        exact absent name (by simp [alphaFreeVariables, member])
      have argumentAbsent : ∀ name,
          name ∈ alphaFreeVariables argument → name ∉ environment := by
        intro name member
        exact absent name (by simp [alphaFreeVariables, member])
      simp [rebaseAlpha, functionHypothesis functionAbsent,
        argumentHypothesis argumentAbsent]

private theorem alphaNormalize_eq_empty_of_environment_fresh
    (environment : List Nat) (term : LambdaTerm)
    (fresh : ∀ name, name ∈ environment →
      name ∉ freeVariables term) :
    alphaNormalize environment term = alphaNormalize [] term := by
  have normalizedFreeVariables :
      alphaFreeVariables (alphaNormalize [] term) =
        freeVariables term := by
    rw [alphaFreeVariables_alphaNormalize_local]
    simp [freeVariablesOutside_eq_filter_local]
  have absent : ∀ name,
      name ∈ alphaFreeVariables (alphaNormalize [] term) →
        name ∉ environment := by
    intro name member envMember
    exact fresh name envMember (by
      simpa [normalizedFreeVariables] using member)
  calc
    alphaNormalize environment term =
        rebaseAlpha environment 0 (alphaNormalize [] term) := by
          simpa using alphaNormalize_append [] environment term
    _ = alphaNormalize [] term :=
      rebaseAlpha_eq_self_of_free_names_absent
        environment 0 (alphaNormalize [] term) absent

private theorem alphaNormalize_no_free_of_name_in_environment
    (name : Nat) (environment : List Nat) (term : LambdaTerm)
    (member : name ∈ environment) :
    name ∉ alphaFreeVariables (alphaNormalize environment term) := by
  have normalizedFreeVariables :=
    alphaFreeVariables_alphaNormalize_local environment term
  rw [normalizedFreeVariables, freeVariablesOutside_eq_filter_local]
  intro filteredMember
  rcases List.mem_filter.mp filteredMember with
    ⟨_, notInEnvironment⟩
  apply notInEnvironment
  simpa using member

private theorem alphaNormalize_no_free_of_name_not_free
    (name : Nat) (environment : List Nat) (term : LambdaTerm)
    (notFree : name ∉ freeVariables term) :
    name ∉ alphaFreeVariables (alphaNormalize environment term) := by
  have normalizedFreeVariables :=
    alphaFreeVariables_alphaNormalize_local environment term
  rw [normalizedFreeVariables, freeVariablesOutside_eq_filter_local]
  intro filteredMember
  exact notFree (List.mem_filter.mp filteredMember).1

theorem alphaSubstitute_noop
    (name : Nat) (replacement term : AlphaTerm)
    (notFree : name ∉ alphaFreeVariables term) :
    alphaSubstitute name replacement term = term := by
  induction term with
  | bound index =>
      rfl
  | free candidate =>
      have different : candidate ≠ name := by
        intro equality
        subst candidate
        exact notFree (by simp [alphaFreeVariables])
      simp [alphaSubstitute, different]
  | lam body inductionHypothesis =>
      have bodyNotFree : name ∉ alphaFreeVariables body := by
        intro member
        exact notFree (by simp [alphaFreeVariables, member])
      simp [alphaSubstitute, inductionHypothesis bodyNotFree]
  | app function argument functionHypothesis argumentHypothesis =>
      have functionNotFree : name ∉ alphaFreeVariables function := by
        intro member
        exact notFree (by simp [alphaFreeVariables, member])
      have argumentNotFree : name ∉ alphaFreeVariables argument := by
        intro member
        exact notFree (by simp [alphaFreeVariables, member])
      simp [alphaSubstitute,
        functionHypothesis functionNotFree,
        argumentHypothesis argumentNotFree]

private theorem freeVariables_mem_allNames_local
    (term : LambdaTerm) (variable : Nat)
    (member : variable ∈ freeVariables term) :
    variable ∈ allNames term := by
  induction term with
  | var name =>
      simpa [freeVariables, allNames] using member
  | lam parameter body inductionHypothesis =>
      have filteredMember :
          variable ∈ (freeVariables body).filter
            (fun name => name != parameter) := by
        simpa [freeVariables] using member
      rcases List.mem_filter.mp filteredMember with
        ⟨_, bodyMember⟩
      exact List.mem_cons_of_mem parameter
        (inductionHypothesis bodyMember)
  | app function argument functionHypothesis argumentHypothesis =>
      have appMember :
          variable ∈ freeVariables function ++ freeVariables argument := by
        simpa [freeVariables] using member
      rcases List.mem_append.mp appMember with
        functionMember | argumentMember
      · exact List.mem_append.mpr
          (Or.inl (functionHypothesis functionMember))
      · exact List.mem_append.mpr
          (Or.inr (argumentHypothesis argumentMember))


/-- Free variables in an alpha-normalized term agree with named free variables. -/
theorem alphaFreeVariables_normalize_empty (term : LambdaTerm) :
    alphaFreeVariables (alphaNormalize [] term) = freeVariables term := by
  rw [alphaFreeVariables_alphaNormalize_local]
  simp [freeVariablesOutside_eq_filter_local]


/--
Alpha-normalizing named substitution is equivalent to substituting a free
name in the normalized source. The external environment must not bind the
target or any free variable of the replacement. Internal binders need no
freshness assumption: substitution alpha-renames a conflicting binder, and
the alpha-normal form makes that renaming invisible.
-/
theorem alphaNormalize_substitute_under_environment
    (name : Nat) (replacement term : LambdaTerm)
    (environment : List Nat)
    (nameNotInEnvironment : name ∉ environment)
    (environmentFresh :
      ∀ binder, binder ∈ environment →
        binder ∉ freeVariables replacement) :
    alphaNormalize environment (substitute name replacement term) =
      alphaSubstitute name (alphaNormalize [] replacement)
        (alphaNormalize environment term) := by
  induction term generalizing environment with
  | var candidate =>
      by_cases matches : candidate = name
      · subst candidate
        have replacementNormalized :=
          alphaNormalize_eq_empty_of_environment_fresh
            environment replacement environmentFresh
        have targetBound :=
          boundIndex_none_of_not_mem_local name environment
            nameNotInEnvironment
        simp [substitute, alphaNormalize, alphaSubstitute,
          targetBound, replacementNormalized]
      · cases bound : boundIndex? candidate environment with
        | none =>
            simp [substitute, alphaNormalize, alphaSubstitute,
              bound, matches]
        | some index =>
            simp [substitute, alphaNormalize, alphaSubstitute, bound]
  | app function argument functionHypothesis argumentHypothesis =>
      simp only [substitute, alphaNormalize, alphaSubstitute]
      rw [functionHypothesis environment nameNotInEnvironment
        environmentFresh]
      rw [argumentHypothesis environment nameNotInEnvironment
        environmentFresh]
  | lam parameter body inductionHypothesis =>
      by_cases shadows : parameter = name
      · have noFreeTarget :=
          alphaNormalize_no_free_of_name_in_environment
            name (parameter :: environment) body (by simp [shadows])
        have noOp :=
          alphaSubstitute_noop name (alphaNormalize [] replacement)
            (alphaNormalize (parameter :: environment) body) noFreeTarget
        simp [substitute, shadows, alphaNormalize, alphaSubstitute, noOp]
      · by_cases targetOccurs : name ∈ freeVariables body
        · by_cases captures : parameter ∈ freeVariables replacement
          · let fresh := freshSubstitutionName name replacement parameter body
            have freshNotNames := freshSubstitutionName_is_fresh
              name replacement parameter body
            have freshNotBody : fresh ∉ allNames body := by
              intro member
              apply freshNotNames
              exact List.mem_append.mpr (Or.inl member)
            have freshNotReplacementNames :
                fresh ∉ allNames replacement := by
              intro member
              apply freshNotNames
              exact List.mem_append.mpr
                (Or.inr (List.mem_append.mpr (Or.inl member)))
            have freshNotReplacementFree :
                fresh ∉ freeVariables replacement := by
              intro member
              exact freshNotReplacementNames
                (freeVariables_mem_allNames_local replacement fresh member)
            have freshNeName : fresh ≠ name := by
              intro equality
              subst fresh
              apply freshNotNames
              simp
            have extendedEnvironmentFresh :
                ∀ binder, binder ∈ fresh :: environment →
                  binder ∉ freeVariables replacement := by
              intro binder member
              rcases List.mem_cons.mp member with
                freshMember | environmentMember
              · cases freshMember
                exact freshNotReplacementFree
              · exact environmentFresh binder environmentMember
            have targetNotExtended :
                name ∉ fresh :: environment := by
              intro member
              rcases List.mem_cons.mp member with
                freshMember | environmentMember
              · exact freshNeName freshMember
              · exact nameNotInEnvironment environmentMember
            have bodyResult :=
              inductionHypothesis (fresh :: environment)
                targetNotExtended extendedEnvironmentFresh
            have renamedBodyEquivalent :
                alphaNormalize (parameter :: environment) body =
                  alphaNormalize (fresh :: environment)
                    (renameBound parameter fresh body) := by
              have enclosingEquivalent :=
                alpha_equivalent_rename_fresh_binder_under_environment
                  parameter fresh body freshNotBody environment
              simpa [alphaNormalize] using enclosingEquivalent
            change
              AlphaTerm.lam
                  (alphaNormalize (fresh :: environment)
                    (substitute name replacement
                      (renameBound parameter fresh body))) =
              AlphaTerm.lam
                  (alphaSubstitute name (alphaNormalize [] replacement)
                    (alphaNormalize (parameter :: environment) body))
            apply congrArg AlphaTerm.lam
            calc
              alphaNormalize (fresh :: environment)
                  (substitute name replacement
                    (renameBound parameter fresh body)) =
                alphaSubstitute name (alphaNormalize [] replacement)
                  (alphaNormalize (fresh :: environment)
                    (renameBound parameter fresh body)) :=
                bodyResult
              _ =
                alphaSubstitute name (alphaNormalize [] replacement)
                  (alphaNormalize (parameter :: environment) body) :=
                congrArg
                  (alphaSubstitute name (alphaNormalize [] replacement))
                  renamedBodyEquivalent.symm
          · have parameterNotFree :
                parameter ∉ freeVariables replacement := captures
            have extendedEnvironmentFresh :
                ∀ binder, binder ∈ parameter :: environment →
                  binder ∉ freeVariables replacement := by
              intro binder member
              rcases List.mem_cons.mp member with
                parameterMember | environmentMember
              · cases parameterMember
                exact parameterNotFree
              · exact environmentFresh binder environmentMember
            have targetNotExtended :
                name ∉ parameter :: environment := by
              intro member
              rcases List.mem_cons.mp member with
                parameterMember | environmentMember
              · exact shadows parameterMember.symm
              · exact nameNotInEnvironment environmentMember
            have bodyResult :=
              inductionHypothesis (parameter :: environment)
                targetNotExtended extendedEnvironmentFresh
            simp [substitute, shadows, targetOccurs,
              alphaNormalize, alphaSubstitute, bodyResult]
        · have noFreeTarget :=
            alphaNormalize_no_free_of_name_not_free
              name (parameter :: environment) body targetOccurs
          have noOp :=
            alphaSubstitute_noop name (alphaNormalize [] replacement)
              (alphaNormalize (parameter :: environment) body) noFreeTarget
          simp [substitute, shadows, targetOccurs, alphaNormalize,
            alphaSubstitute, noOp]

/--
Substitution is compatible with alpha-equivalence of arbitrary source terms.
No presentation of the equivalence as a sequence of binder-renaming steps
is required, and capture-avoidance choices remain internal to substitution.
-/
theorem substitute_respects_alpha_equivalent_source
    (name : Nat) (replacement left right : LambdaTerm)
    (sourcesEquivalent : AlphaEquivalent left right) :
    AlphaEquivalent
      (substitute name replacement left)
      (substitute name replacement right) := by
  change
    alphaNormalize [] (substitute name replacement left) =
      alphaNormalize [] (substitute name replacement right)
  rw [alphaNormalize_substitute_under_environment
    name replacement left [] (by simp) (by simp)]
  rw [alphaNormalize_substitute_under_environment
    name replacement right [] (by simp) (by simp)]
  exact congrArg
    (alphaSubstitute name (alphaNormalize [] replacement))
    sourcesEquivalent

/--
Capture-avoiding substitution respects alpha-equivalence of its replacement
for every source term, including terms whose binders require capture avoidance.
-/
theorem substitute_respects_alpha_equivalent_replacement_unrestricted
    (name : Nat) (term firstReplacement secondReplacement : LambdaTerm)
    (replacementsEquivalent :
      AlphaEquivalent firstReplacement secondReplacement) :
    AlphaEquivalent
      (substitute name firstReplacement term)
      (substitute name secondReplacement term) := by
  change
    alphaNormalize [] (substitute name firstReplacement term) =
      alphaNormalize [] (substitute name secondReplacement term)
  rw [alphaNormalize_substitute_under_environment
    name firstReplacement term [] (by simp) (by simp)]
  rw [alphaNormalize_substitute_under_environment
    name secondReplacement term [] (by simp) (by simp)]
  exact congrArg
    (fun replacement =>
      alphaSubstitute name replacement (alphaNormalize [] term))
    replacementsEquivalent

/--
Substitution is jointly compatible with alpha-equivalence of both its source
and replacement. This covers arbitrary capture-avoiding substitutions: the
fresh names chosen on either side need not agree.
-/
theorem substitute_respects_alpha_equivalent_source_and_replacement
    (name : Nat)
    (leftReplacement rightReplacement left right : LambdaTerm)
    (sourcesEquivalent : AlphaEquivalent left right)
    (replacementsEquivalent :
      AlphaEquivalent leftReplacement rightReplacement) :
    AlphaEquivalent
      (substitute name leftReplacement left)
      (substitute name rightReplacement right) := by
  exact AlphaEquivalent.trans
    (substitute_respects_alpha_equivalent_source
      name leftReplacement left right sourcesEquivalent)
    (substitute_respects_alpha_equivalent_replacement_unrestricted
      name right leftReplacement rightReplacement replacementsEquivalent)

end Tect.Universality
