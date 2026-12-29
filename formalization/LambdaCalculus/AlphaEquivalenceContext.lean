import LambdaCalculus.LambdaCalculus

namespace Tect.Universality

/--
Reinterpret free names in an alpha-normalized term using an additional
outer binder environment. Bound indices already present in the term remain
unchanged; names found in the outer environment become indices beyond the
term's own binders.
-/
def rebaseAlpha (environment : List Nat) (depth : Nat) : AlphaTerm → AlphaTerm
  | .bound index => .bound index
  | .free name =>
      match boundIndex? name environment with
      | some index => .bound (depth + index)
      | none => .free name
  | .lam body => .lam (rebaseAlpha environment (depth + 1) body)
  | .app function argument =>
      .app (rebaseAlpha environment depth function)
        (rebaseAlpha environment depth argument)

private theorem boundIndex_append
    (name : Nat) (prefix suffix : List Nat) :
    boundIndex? name (prefix ++ suffix) =
      match boundIndex? name prefix with
      | some index => some index
      | none =>
          (boundIndex? name suffix).map
            (fun index => prefix.length + index) := by
  induction prefix with
  | nil =>
      simp [boundIndex?]
  | cons head rest inductionHypothesis =>
      by_cases matches : name == head
      · simp [boundIndex?, matches]
      · simp [boundIndex?, matches, inductionHypothesis,
          List.length_cons, Nat.add_assoc]

/--
Alpha-normalization under an extended outer environment is obtained by
rebasing the free names of the original normalization. This makes the
environmental behavior of de Bruijn normalization explicit.
-/
theorem alphaNormalize_append
    (prefix suffix : List Nat) (term : LambdaTerm) :
    alphaNormalize (prefix ++ suffix) term =
      rebaseAlpha suffix prefix.length (alphaNormalize prefix term) := by
  induction term generalizing prefix with
  | var name =>
      rw [boundIndex_append]
      cases prefixBound : boundIndex? name prefix <;>
        cases suffixBound : boundIndex? name suffix <;>
        simp [alphaNormalize, rebaseAlpha, prefixBound, suffixBound]
  | lam parameter body inductionHypothesis =>
      simp only [alphaNormalize, rebaseAlpha]
      have bodyResult :=
        inductionHypothesis (prefix := parameter :: prefix)
      simpa using bodyResult
  | app function argument ihFunction ihArgument =>
      simp [alphaNormalize, rebaseAlpha, ihFunction, ihArgument]

/--
Alpha-equivalent terms remain equivalent when viewed beneath any additional
outer binder environment.
-/
theorem AlphaEquivalent.under_environment
    {left right : LambdaTerm}
    (equivalent : AlphaEquivalent left right)
    (environment : List Nat) :
    alphaNormalize environment left =
      alphaNormalize environment right := by
  have leftRebased :=
    alphaNormalize_append [] environment left
  have rightRebased :=
    alphaNormalize_append [] environment right
  change alphaNormalize [] left = alphaNormalize [] right at equivalent
  calc
    alphaNormalize environment left =
        rebaseAlpha environment 0 (alphaNormalize [] left) := by
          simpa using leftRebased
    _ = rebaseAlpha environment 0 (alphaNormalize [] right) := by
          rw [equivalent]
    _ = alphaNormalize environment right := by
          symm
          simpa using rightRebased

/-- Alpha-equivalence is a congruence for application. -/
theorem AlphaEquivalent.application_congr
    {leftFunction rightFunction leftArgument rightArgument : LambdaTerm}
    (functionEquivalent :
      AlphaEquivalent leftFunction rightFunction)
    (argumentEquivalent :
      AlphaEquivalent leftArgument rightArgument) :
    AlphaEquivalent
      (.app leftFunction leftArgument)
      (.app rightFunction rightArgument) := by
  change
    AlphaTerm.app
      (alphaNormalize [] leftFunction)
      (alphaNormalize [] leftArgument) =
    AlphaTerm.app
      (alphaNormalize [] rightFunction)
      (alphaNormalize [] rightArgument)
  rw [functionEquivalent, argumentEquivalent]

/-- Alpha-equivalence is a congruence beneath a lambda binder. -/
theorem AlphaEquivalent.abstraction_congr
    (parameter : Nat) {left right : LambdaTerm}
    (bodyEquivalent : AlphaEquivalent left right) :
    AlphaEquivalent (.lam parameter left) (.lam parameter right) := by
  change
    AlphaTerm.lam (alphaNormalize [parameter] left) =
      AlphaTerm.lam (alphaNormalize [parameter] right)
  exact congrArg AlphaTerm.lam
    (bodyEquivalent.under_environment [parameter])

/--
A fresh alpha-renaming of an abstraction remains valid beneath any fixed
outer binder environment. This is the context-closed form of the existing
fresh-binder theorem.
-/
theorem alpha_equivalent_rename_fresh_binder_under_environment
    (oldName newName : Nat) (body : LambdaTerm)
    (fresh : newName ∉ allNames body)
    (environment : List Nat) :
    alphaNormalize environment (.lam oldName body) =
      alphaNormalize environment
        (.lam newName (renameBound oldName newName body)) := by
  exact
    (alpha_equivalent_rename_fresh_binder
      oldName newName body fresh).under_environment environment

end Tect.Universality
