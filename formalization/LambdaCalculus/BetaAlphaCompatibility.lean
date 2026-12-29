import LambdaCalculus.SubstitutionCompositionAlpha
import LambdaCalculus.AlphaBeta
import LambdaCalculus.AlphaEquivalenceContext

namespace Tect.Universality

/-- Names in free-variable lists also occur in the complete term syntax. -/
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

/-- Rename one free name in an alpha-normalized term. -/
def alphaRenameFree (oldName newName : Nat) : AlphaTerm → AlphaTerm
  | .bound index => .bound index
  | .free name =>
      if name == oldName then .free newName else .free name
  | .lam body => .lam (alphaRenameFree oldName newName body)
  | .app function argument =>
      .app (alphaRenameFree oldName newName function)
        (alphaRenameFree oldName newName argument)

private theorem alphaRenameFree_noop
    (oldName newName : Nat) (term : AlphaTerm)
    (notFree : oldName ∉ alphaFreeVariables term) :
    alphaRenameFree oldName newName term = term := by
  induction term with
  | bound index =>
      rfl
  | free name =>
      have different : name ≠ oldName := by
        intro equality
        subst name
        exact notFree (by simp [alphaFreeVariables])
      simp [alphaRenameFree, different]
  | lam body inductionHypothesis =>
      have bodyNotFree : oldName ∉ alphaFreeVariables body := by
        intro member
        exact notFree (by simp [alphaFreeVariables, member])
      simp [alphaRenameFree, inductionHypothesis bodyNotFree]
  | app function argument functionHypothesis argumentHypothesis =>
      have functionNotFree : oldName ∉ alphaFreeVariables function := by
        intro member
        exact notFree (by simp [alphaFreeVariables, member])
      have argumentNotFree : oldName ∉ alphaFreeVariables argument := by
        intro member
        exact notFree (by simp [alphaFreeVariables, member])
      simp [alphaRenameFree,
        functionHypothesis functionNotFree,
        argumentHypothesis argumentNotFree]

/--
Changing the renamed free name to a fresh name commutes with substitution
for the corresponding old name. The replacement itself need not be fresh:
substitution does not recurse into an inserted replacement.
-/
private theorem alphaSubstitute_commutes_with_free_rename
    (oldName newName : Nat) (replacement term : AlphaTerm)
    (newNameNotFree : newName ∉ alphaFreeVariables term) :
    alphaSubstitute newName replacement
        (alphaRenameFree oldName newName term) =
      alphaSubstitute oldName replacement term := by
  induction term with
  | bound index =>
      rfl
  | free candidate =>
      by_cases candidateIsOld : candidate = oldName
      · subst candidate
        have oldNeNew : oldName ≠ newName := by
          intro equality
          subst newName
          exact newNameNotFree (by simp [alphaFreeVariables])
        simp [alphaRenameFree, alphaSubstitute, oldNeNew]
      · have candidateNeNew : candidate ≠ newName := by
          intro equality
          subst candidate
          exact newNameNotFree (by simp [alphaFreeVariables])
        simp [alphaRenameFree, alphaSubstitute,
          candidateIsOld, candidateNeNew]
  | lam body inductionHypothesis =>
      have bodyNotFree : newName ∉ alphaFreeVariables body := by
        intro member
        exact newNameNotFree (by simp [alphaFreeVariables, member])
      simp [alphaRenameFree, alphaSubstitute,
        inductionHypothesis bodyNotFree]
  | app function argument functionHypothesis argumentHypothesis =>
      have functionNotFree :
          newName ∉ alphaFreeVariables function := by
        intro member
        exact newNameNotFree (by simp [alphaFreeVariables, member])
      have argumentNotFree :
          newName ∉ alphaFreeVariables argument := by
        intro member
        exact newNameNotFree (by simp [alphaFreeVariables, member])
      simp [alphaRenameFree, alphaSubstitute,
        functionHypothesis functionNotFree,
        argumentHypothesis argumentNotFree]

/--
Environment-parametric form of the preceding theorem. The old name must be
free relative to the outer environment; the new name must avoid both the
environment and the term.
-/
theorem alphaNormalize_renameBound_eq_alphaRenameFree_under_environment
    (oldName newName : Nat) (environment : List Nat) (term : LambdaTerm)
    (oldNameNotInEnvironment : oldName ∉ environment)
    (newNameNotInEnvironment : newName ∉ environment)
    (newNameNotInTerm : newName ∉ allNames term) :
    alphaNormalize environment (renameBound oldName newName term) =
      alphaRenameFree oldName newName (alphaNormalize environment term) := by
  induction term generalizing environment with
  | var candidate =>
      by_cases candidateIsOld : candidate = oldName
      · subst candidate
        have oldBound : boundIndex? oldName environment = none := by
          cases bound : boundIndex? oldName environment with
          | none => rfl
          | some index =>
              have contains : environment.contains oldName = true := by
                simpa [bound] using
                  (boundIndex_isSome_iff_contains_local oldName environment)
              have member : oldName ∈ environment := by
                simpa using contains
              exact False.elim (oldNameNotInEnvironment member)
        have newBound : boundIndex? newName environment = none := by
          cases bound : boundIndex? newName environment with
          | none => rfl
          | some index =>
              have contains : environment.contains newName = true := by
                simpa [bound] using
                  (boundIndex_isSome_iff_contains_local newName environment)
              have member : newName ∈ environment := by
                simpa using contains
              exact False.elim (newNameNotInEnvironment member)
        simp [renameBound, alphaNormalize, alphaRenameFree,
          oldBound, newBound]
      · have candidateNotNew : candidate ≠ newName := by
          intro equality
          subst candidate
          exact newNameNotInTerm (by simp [allNames])
        by_cases bound : (boundIndex? candidate environment).isSome
        · cases indexResult : boundIndex? candidate environment with
          | none =>
              simp at bound
          | some index =>
              simp [renameBound, alphaNormalize, alphaRenameFree,
                candidateIsOld, indexResult]
        · have absent : boundIndex? candidate environment = none := by
            cases indexResult : boundIndex? candidate environment with
            | none => rfl
            | some index => simp [indexResult] at bound
          simp [renameBound, alphaNormalize, alphaRenameFree,
            candidateIsOld, candidateNotNew, absent]
  | app function argument functionHypothesis argumentHypothesis =>
      have functionFresh : newName ∉ allNames function := by
        intro member
        exact newNameNotInTerm (List.mem_append.mpr (Or.inl member))
      have argumentFresh : newName ∉ allNames argument := by
        intro member
        exact newNameNotInTerm (List.mem_append.mpr (Or.inr member))
      simp only [renameBound, alphaNormalize, alphaRenameFree]
      rw [functionHypothesis environment oldNameNotInEnvironment
        newNameNotInEnvironment functionFresh]
      rw [argumentHypothesis environment oldNameNotInEnvironment
        newNameNotInEnvironment argumentFresh]
  | lam parameter body inductionHypothesis =>
      by_cases parameterIsOld : parameter = oldName
      · subst parameter
        have oldAbsent :
            oldName ∉ alphaFreeVariables
              (alphaNormalize (oldName :: environment) body) :=
          alphaNormalize_no_free_of_name_in_environment
            oldName (oldName :: environment) body (by simp)
        have alphaNoop :=
          alphaRenameFree_noop oldName newName
            (alphaNormalize (oldName :: environment) body) oldAbsent
        simp [renameBound, alphaNormalize, alphaRenameFree, alphaNoop]
      · have oldNotExtended : oldName ∉ parameter :: environment := by
          intro member
          rcases List.mem_cons.mp member with parameterMember | envMember
          · exact parameterIsOld parameterMember.symm
          · exact oldNameNotInEnvironment envMember
        have newNotExtended : newName ∉ parameter :: environment := by
          intro member
          rcases List.mem_cons.mp member with parameterMember | envMember
          · have newNeParameter : newName ≠ parameter := by
              intro equality
              subst parameter
              exact newNameNotInTerm (by simp [allNames])
            exact newNeParameter parameterMember
          · exact newNameNotInEnvironment envMember
        have bodyFresh : newName ∉ allNames body := by
          intro member
          exact newNameNotInTerm (List.mem_cons_of_mem parameter member)
        simp only [renameBound, alphaNormalize, alphaRenameFree,
          if_neg (by simpa using parameterIsOld)]
        rw [inductionHypothesis (parameter :: environment)
          oldNotExtended newNotExtended bodyFresh]

/--
Renaming a bound occurrence in a named term to a globally fresh name
corresponds exactly to renaming the corresponding free name in its
alpha-normal form.
-/
theorem alphaNormalize_renameBound_eq_alphaRenameFree
    (oldName newName : Nat) (term : LambdaTerm)
    (newNameNotInTerm : newName ∉ allNames term) :
    alphaNormalize [] (renameBound oldName newName term) =
      alphaRenameFree oldName newName (alphaNormalize [] term) := by
  have general :=
    alphaNormalize_renameBound_eq_alphaRenameFree_under_environment
      oldName newName [] term (by simp) (by simp) newNameNotInTerm
  simpa using general

/--
Alpha-normalizing a capture-avoiding substitution is the same as
substituting the replacement's alpha-normal form for a free name in the
source's alpha-normal form. The empty environment is used here because the
result of a beta contraction is no longer beneath its lambda binder.
-/
private theorem alphaNormalize_substitute_empty
    (name : Nat) (replacement term : LambdaTerm) :
    alphaNormalize [] (substitute name replacement term) =
      alphaSubstitute name (alphaNormalize [] replacement)
        (alphaNormalize [] term) := by
  exact alphaNormalize_substitute_under_environment
    name replacement term [] (by simp) (by simp)

/--
A root beta contraction is invariant, modulo alpha-equivalence, under a
fresh renaming of its abstraction binder. No freshness restriction is
imposed on the argument: alpha-normalized substitution makes any internal
capture-avoidance choices unobservable.
-/
theorem betaContract_respects_fresh_binder_renaming
    (oldName newName : Nat) (body argument : LambdaTerm)
    (newNameNotInBody : newName ∉ allNames body) :
    AlphaEquivalent
      (substitute oldName argument body)
      (substitute newName argument (renameBound oldName newName body)) := by
  change
    alphaNormalize [] (substitute oldName argument body) =
      alphaNormalize []
        (substitute newName argument (renameBound oldName newName body))
  rw [alphaNormalize_substitute_empty, alphaNormalize_substitute_empty]
  rw [alphaNormalize_renameBound_eq_alphaRenameFree
    oldName newName body newNameNotInBody]
  exact
    (alphaSubstitute_commutes_with_free_rename
      oldName newName (alphaNormalize [] argument)
      (alphaNormalize [] body) (by
        intro member
        have normalizedFree :=
          alphaFreeVariables_alphaNormalize_local [] body
        rw [normalizedFree, freeVariablesOutside_eq_filter_local] at member
        rcases List.mem_filter.mp member with
          ⟨freeMember, _⟩
        exact newNameNotInBody
          (freeVariables_mem_allNames_local body newName freeMember))).symm

/-- Alpha terms that are normalized without an outer environment are scoped. -/
private def AlphaWellScoped (depth : Nat) : AlphaTerm → Prop
  | .bound index => index < depth
  | .free _ => True
  | .lam body => AlphaWellScoped (depth + 1) body
  | .app function argument =>
      AlphaWellScoped depth function ∧ AlphaWellScoped depth argument

private theorem boundIndex_some_lt_length
    (name : Nat) (environment : List Nat) (index : Nat)
    (found : boundIndex? name environment = some index) :
    index < environment.length := by
  induction environment generalizing index with
  | nil =>
      simp [boundIndex?] at found
  | cons parameter rest inductionHypothesis =>
      by_cases matches : name == parameter
      · simp [boundIndex?, matches] at found
        subst index
        simp
      · simp [boundIndex?, matches] at found
        cases tail : boundIndex? name rest with
        | none =>
            simp [tail] at found
        | some tailIndex =>
            have indexEquality : index = tailIndex + 1 := by
              simpa [tail] using found
            subst index
            have tailBound := inductionHypothesis tailIndex tail
            simp
            omega

private theorem alphaNormalize_wellScoped
    (environment : List Nat) (term : LambdaTerm) :
    AlphaWellScoped environment.length (alphaNormalize environment term) := by
  induction term generalizing environment with
  | var name =>
      cases found : boundIndex? name environment with
      | none =>
          simp [alphaNormalize, AlphaWellScoped, found]
      | some index =>
          have indexBound :=
            boundIndex_some_lt_length name environment index found
          simp [alphaNormalize, AlphaWellScoped, found, indexBound]
  | lam parameter body inductionHypothesis =>
      simpa [alphaNormalize, AlphaWellScoped] using
        inductionHypothesis (parameter :: environment)
  | app function argument functionHypothesis argumentHypothesis =>
      exact ⟨functionHypothesis environment, argumentHypothesis environment⟩

private def unbaseAlpha (name : Nat) (depth : Nat) : AlphaTerm → AlphaTerm
  | .bound index =>
      if index == depth then .free name else .bound index
  | .free candidate => .free candidate
  | .lam body => .lam (unbaseAlpha name (depth + 1) body)
  | .app function argument =>
      .app (unbaseAlpha name depth function)
        (unbaseAlpha name depth argument)

private theorem unbaseAlpha_rebaseAlpha
    (name depth : Nat) (term : AlphaTerm)
    (scoped : AlphaWellScoped depth term) :
    unbaseAlpha name depth (rebaseAlpha [name] depth term) = term := by
  induction term generalizing depth with
  | bound index =>
      have indexLt : index < depth := scoped
      simp [unbaseAlpha, rebaseAlpha, indexLt]
  | free candidate =>
      by_cases matches : candidate = name
      · simp [unbaseAlpha, rebaseAlpha, matches]
      · simp [unbaseAlpha, rebaseAlpha, matches]
  | lam body inductionHypothesis =>
      simp [unbaseAlpha, rebaseAlpha,
        inductionHypothesis (depth + 1) scoped]
  | app function argument functionHypothesis argumentHypothesis =>
      simp [unbaseAlpha, rebaseAlpha,
        functionHypothesis depth scoped.1,
        argumentHypothesis depth scoped.2]

private theorem rebaseAlpha_singleton_injective
    (name depth : Nat) {left right : AlphaTerm}
    (leftScoped : AlphaWellScoped depth left)
    (rightScoped : AlphaWellScoped depth right)
    (equivalent :
      rebaseAlpha [name] depth left = rebaseAlpha [name] depth right) :
    left = right := by
  have leftUnbased :=
    unbaseAlpha_rebaseAlpha name depth left leftScoped
  have rightUnbased :=
    unbaseAlpha_rebaseAlpha name depth right rightScoped
  calc
    left = unbaseAlpha name depth (rebaseAlpha [name] depth left) :=
      leftUnbased.symm
    _ = unbaseAlpha name depth (rebaseAlpha [name] depth right) :=
      congrArg (unbaseAlpha name depth) equivalent
    _ = right := rightUnbased

/--
Adding the same single outer binder to both terms does not lose information
from their alpha-normal forms. The normalization is injective on terms
normalized without an environment because an outer-bound index cannot
collide with an internally bound index.
-/
private theorem alphaNormalize_singleton_environment_injective
    (name : Nat) (left right : LambdaTerm)
    (equivalent :
      alphaNormalize [name] left = alphaNormalize [name] right) :
    AlphaEquivalent left right := by
  have leftScoped := alphaNormalize_wellScoped [] left
  have rightScoped := alphaNormalize_wellScoped [] right
  have leftRebased := alphaNormalize_append [] [name] left
  have rightRebased := alphaNormalize_append [] [name] right
  change alphaNormalize [] left = alphaNormalize [] right
  apply rebaseAlpha_singleton_injective name 0 leftScoped rightScoped
  calc
    rebaseAlpha [name] 0 (alphaNormalize [] left) =
        alphaNormalize [name] left := by
          simpa using leftRebased.symm
    _ = alphaNormalize [name] right := equivalent
    _ = rebaseAlpha [name] 0 (alphaNormalize [] right) := by
          simpa using rightRebased

/-- Alpha-equivalent abstractions with the same binder have alpha-equivalent bodies. -/
private theorem AlphaEquivalent.same_binder_body
    (name : Nat) {left right : LambdaTerm}
    (equivalent : AlphaEquivalent (.lam name left) (.lam name right)) :
    AlphaEquivalent left right := by
  have bodyEnvironmentEquivalent :
      alphaNormalize [name] left = alphaNormalize [name] right := by
    change AlphaTerm.lam (alphaNormalize [name] left) =
      AlphaTerm.lam (alphaNormalize [name] right) at equivalent
    injection equivalent with bodyEquality
    exact bodyEquality
  exact alphaNormalize_singleton_environment_injective
    name left right bodyEnvironmentEquivalent

/--
Arbitrary alpha-equivalent root beta redexes have alpha-equivalent
contracta, even when their abstraction binders and arguments use different
names.
-/
theorem betaContract_respects_alpha_equivalent_redex
    (leftBinder rightBinder : Nat)
    (leftBody rightBody leftArgument rightArgument : LambdaTerm)
    (abstractions :
      AlphaEquivalent (.lam leftBinder leftBody)
        (.lam rightBinder rightBody))
    (arguments : AlphaEquivalent leftArgument rightArgument) :
    AlphaEquivalent
      (substitute leftBinder leftArgument leftBody)
      (substitute rightBinder rightArgument rightBody) := by
  let commonBinder :=
    freshName
      (allNames leftBody ++ allNames rightBody ++
        [leftBinder, rightBinder])
  have commonFresh :
      commonBinder ∉
        allNames leftBody ++ allNames rightBody ++
          [leftBinder, rightBinder] :=
    freshName_is_fresh _
  have commonFreshLeft : commonBinder ∉ allNames leftBody := by
    intro member
    exact commonFresh (List.mem_append.mpr (Or.inl member))
  have commonFreshRight : commonBinder ∉ allNames rightBody := by
    intro member
    exact commonFresh
      (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl member))))
  have leftBinderEquivalent :=
    alpha_equivalent_rename_fresh_binder
      leftBinder commonBinder leftBody commonFreshLeft
  have rightBinderEquivalent :=
    alpha_equivalent_rename_fresh_binder
      rightBinder commonBinder rightBody commonFreshRight
  have renamedAbstractionsEquivalent :
      AlphaEquivalent
        (.lam commonBinder
          (renameBound leftBinder commonBinder leftBody))
        (.lam commonBinder
          (renameBound rightBinder commonBinder rightBody)) :=
    AlphaEquivalent.trans leftBinderEquivalent.symm
      (AlphaEquivalent.trans abstractions rightBinderEquivalent)
  have renamedBodiesEquivalent :=
    AlphaEquivalent.same_binder_body commonBinder
      renamedAbstractionsEquivalent
  have renamedContractaEquivalent :=
    substitute_respects_alpha_equivalent_source_and_replacement
      commonBinder leftArgument rightArgument
      (renameBound leftBinder commonBinder leftBody)
      (renameBound rightBinder commonBinder rightBody)
      renamedBodiesEquivalent arguments
  exact AlphaEquivalent.trans
    (betaContract_respects_fresh_binder_renaming
      leftBinder commonBinder leftBody leftArgument commonFreshLeft)
    (AlphaEquivalent.trans renamedContractaEquivalent
      (betaContract_respects_fresh_binder_renaming
        rightBinder commonBinder rightBody rightArgument commonFreshRight).symm)


/--
Regression example: the left presentation triggers capture-avoiding
renaming of its inner binder, while the alpha-equivalent right presentation
does not. Their root beta contracta are nevertheless alpha-equivalent.
-/
theorem betaContract_alpha_equivalent_capture_example :
    AlphaEquivalent
      (substitute 0 (.var 1) (.lam 1 (.var 0)))
      (substitute 42 (.var 1) (.lam 99 (.var 42))) := by
  apply betaContract_respects_alpha_equivalent_redex 0 42
  · rfl
  · exact AlphaEquivalent.refl (.var 1)

/--
Alpha-equivalent representations of a source term can simulate every
compatible one-step beta reduction, including reductions beneath abstractions
and in either side of applications.
-/
theorem beta_respects_alpha_equivalence
    {source source' target : LambdaTerm}
    (sourcesEquivalent : AlphaEquivalent source source')
    (reduction : Beta source target) :
    ∃ target',
      Beta source' target' ∧
      AlphaEquivalent target target' := by
  have sourceNormalized :
      alphaNormalize [] source' = alphaNormalize [] source :=
    sourcesEquivalent.symm
  obtain ⟨target', targetReduction, targetNormalized⟩ :=
    alphaBeta_lifts_to_named (beta_to_alphaBeta [] reduction)
      [] (by simp) source' sourceNormalized
  exact ⟨target', targetReduction, targetNormalized.symm⟩

/-- Reflexive-transitive closure of compatible beta reduction. -/
inductive BetaMulti : LambdaTerm → LambdaTerm → Prop where
  | refl (term : LambdaTerm) : BetaMulti term term
  | step {source intermediate target : LambdaTerm} :
      Beta source intermediate →
      BetaMulti intermediate target →
      BetaMulti source target

/--
Alpha-equivalent terms simulate one another for every finite beta-reduction
sequence, modulo alpha-equivalence of the final results.
-/
theorem betaMulti_respects_alpha_equivalence
    {source target : LambdaTerm}
    (reduction : BetaMulti source target) :
    ∀ source', AlphaEquivalent source source' →
      ∃ target',
        BetaMulti source' target' ∧
        AlphaEquivalent target target' := by
  induction reduction with
  | refl term =>
      intro source' sourceEquivalent
      exact ⟨source', BetaMulti.refl source', sourceEquivalent⟩
  | step oneStep remainder inductionHypothesis =>
      intro source' sourceEquivalent
      obtain ⟨intermediate', mappedStep, intermediateEquivalent⟩ :=
        beta_respects_alpha_equivalence sourceEquivalent oneStep
      obtain ⟨target', mappedRemainder, targetEquivalent⟩ :=
        inductionHypothesis intermediate' intermediateEquivalent
      exact
        ⟨target', BetaMulti.step mappedStep mappedRemainder, targetEquivalent⟩

/--
Regression: a beta argument refers to an enclosing binder, and the contracted
body places that reference beneath another lambda. This checks that de Bruijn
instantiation shifts the replacement rather than capturing the inner binder.
-/
theorem beta_alpha_shift_under_abstraction_example :
    ∃ target',
      Beta
        (.lam 17
          (.app
            (.lam 29 (.lam 31 (.var 29)))
            (.var 17)))
        target' ∧
      AlphaEquivalent
        (.lam 17 (.lam 31 (.var 17)))
        target' := by
  have sourceReduction :
      Beta
        (.lam 17
          (.app
            (.lam 29 (.lam 31 (.var 29)))
            (.var 17)))
        (.lam 17 (.lam 31 (.var 17))) := by
    apply Beta.abstraction
    apply Beta.contract
    rfl
  exact beta_respects_alpha_equivalence (by rfl) sourceReduction

end Tect.Universality
