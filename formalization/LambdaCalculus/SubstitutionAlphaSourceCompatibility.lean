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

private theorem alphaSubstitute_noop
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

private theorem binderSafeReplacement_body_local
    {parameter : Nat} {body replacement : LambdaTerm}
    (safe : BinderSafeReplacement (.lam parameter body) replacement) :
    BinderSafeReplacement body replacement := by
  intro candidate member
  apply safe candidate
  exact List.mem_cons_of_mem parameter member

/--
Alpha-normalizing named substitution is equivalent to substituting a free
name in the normalized source. The environment is kept fresh for the
replacement and must not bind the target name. Binder safety prevents the
named substitution from taking its alpha-renaming branch.
-/
private theorem alphaNormalize_substitute_under_environment
    (name : Nat) (replacement term : LambdaTerm)
    (environment : List Nat)
    (nameNotInEnvironment : name ∉ environment)
    (environmentFresh :
      ∀ binder, binder ∈ environment →
        binder ∉ freeVariables replacement)
    (replacementSafe : BinderSafeReplacement term replacement) :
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
      have functionSafe : BinderSafeReplacement function replacement := by
        intro binder member
        apply replacementSafe binder
        exact List.mem_append.mpr (Or.inl member)
      have argumentSafe : BinderSafeReplacement argument replacement := by
        intro binder member
        apply replacementSafe binder
        exact List.mem_append.mpr (Or.inr member)
      simp only [substitute, alphaNormalize, alphaSubstitute]
      rw [functionHypothesis environment nameNotInEnvironment
        environmentFresh functionSafe]
      rw [argumentHypothesis environment nameNotInEnvironment
        environmentFresh argumentSafe]
  | lam parameter body inductionHypothesis =>
      by_cases shadows : parameter = name
      · have noFreeTarget :=
          alphaNormalize_no_free_of_name_in_environment
            name (parameter :: environment) body (by simp [shadows])
        have noOp :=
          alphaSubstitute_noop name (alphaNormalize [] replacement)
            (alphaNormalize (parameter :: environment) body) noFreeTarget
        simp [substitute, shadows, alphaNormalize, alphaSubstitute, noOp]
      · have parameterNeName : parameter ≠ name := by
          intro equality
          exact shadows equality.symm
        have parameterNotFree :
            parameter ∉ freeVariables replacement :=
          replacementSafe parameter (by simp [allNames])
        have bodySafe :=
          binderSafeReplacement_body_local
            (parameter := parameter) (body := body) replacementSafe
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
          · exact parameterNeName parameterMember
          · exact nameNotInEnvironment environmentMember
        by_cases targetOccurs : name ∈ freeVariables body
        · have bodyResult :=
            inductionHypothesis (parameter :: environment)
              targetNotExtended extendedEnvironmentFresh bodySafe
          simp [substitute, shadows, targetOccurs, parameterNotFree,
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
Substitution is compatible with alpha-equivalence of arbitrary source terms
when the replacement is binder-safe for both sources. This source-side
theorem no longer requires the alpha-equivalence to be presented as one
particular fresh-binder renaming.
-/
theorem substitute_respects_alpha_equivalent_source
    (name : Nat) (replacement left right : LambdaTerm)
    (sourcesEquivalent : AlphaEquivalent left right)
    (leftSafe : BinderSafeReplacement left replacement)
    (rightSafe : BinderSafeReplacement right replacement) :
    AlphaEquivalent
      (substitute name replacement left)
      (substitute name replacement right) := by
  change
    alphaNormalize [] (substitute name replacement left) =
      alphaNormalize [] (substitute name replacement right)
  rw [alphaNormalize_substitute_under_environment
    name replacement left [] (by simp) (by simp) leftSafe]
  rw [alphaNormalize_substitute_under_environment
    name replacement right [] (by simp) (by simp) rightSafe]
  exact congrArg
    (alphaSubstitute name (alphaNormalize [] replacement))
    sourcesEquivalent


/--
Substitution is jointly compatible with alpha-equivalence of both its source
and replacement when the replacements are binder-safe for the corresponding
sources. Alpha-equivalent replacements have the same free-variable list, so
the safety conditions can be transferred across the replacement equivalence.
-/
theorem substitute_respects_alpha_equivalent_source_and_replacement
    (name : Nat)
    (leftReplacement rightReplacement left right : LambdaTerm)
    (sourcesEquivalent : AlphaEquivalent left right)
    (replacementsEquivalent :
      AlphaEquivalent leftReplacement rightReplacement)
    (leftSafe :
      BinderSafeReplacement left leftReplacement)
    (rightSafe :
      BinderSafeReplacement right rightReplacement) :
    AlphaEquivalent
      (substitute name leftReplacement left)
      (substitute name rightReplacement right) := by
  have rightSafeForLeftReplacement :
      BinderSafeReplacement right leftReplacement := by
    intro binder member
    apply rightSafe binder
    rw [← replacementsEquivalent.freeVariables_eq]
    exact member
  have sourceCompatibility :=
    substitute_respects_alpha_equivalent_source
      name leftReplacement left right sourcesEquivalent
      leftSafe rightSafeForLeftReplacement
  have replacementCompatibility :=
    substitute_respects_alpha_equivalent_replacement
      name right leftReplacement rightReplacement
      replacementsEquivalent rightSafeForLeftReplacement rightSafe
  exact AlphaEquivalent.trans sourceCompatibility replacementCompatibility

end Tect.Universality
