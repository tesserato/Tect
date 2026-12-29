import Tect.Core.Types

namespace Tect.Universality

/--
Untyped lambda terms with named binders.

Names are natural numbers. Substitution below is capture-avoiding: when a
binder would capture a free variable of the replacement, the binder is
renamed to a fresh name before substitution proceeds.
-/
inductive LambdaTerm where
  | var (name : Nat)
  | lam (parameter : Nat) (body : LambdaTerm)
  | app (function argument : LambdaTerm)
  deriving DecidableEq, Repr

open LambdaTerm

/-- Free variable names, retaining duplicates because only membership matters. -/
def freeVariables : LambdaTerm → List Nat
  | .var name => [name]
  | .lam parameter body =>
      (freeVariables body).filter (fun name => name != parameter)
  | .app function argument =>
      freeVariables function ++ freeVariables argument

/-- Every name occurring either as a variable or as a binder. -/
def allNames : LambdaTerm → List Nat
  | .var name => [name]
  | .lam parameter body => parameter :: allNames body
  | .app function argument => allNames function ++ allNames argument

/-- Choose a name strictly greater than every name in the supplied list. -/
def freshName (names : List Nat) : Nat :=
  names.foldl max 0 + 1

/--
Rename occurrences bound by an enclosing binder. A nested binder with the
same name shadows that enclosing binder, so its body is left unchanged.
-/
def renameBound (oldName newName : Nat) : LambdaTerm → LambdaTerm
  | .var name =>
      if name == oldName then .var newName else .var name
  | .lam parameter body =>
      if parameter == oldName then
        .lam parameter body
      else
        .lam parameter (renameBound oldName newName body)
  | .app function argument =>
      .app (renameBound oldName newName function)
        (renameBound oldName newName argument)

/--
Choose the replacement binder name used when substituting beneath a binder
that would otherwise capture a free variable of the replacement.
-/
def freshSubstitutionName (name : Nat) (replacement : LambdaTerm)
    (parameter : Nat) (body : LambdaTerm) : Nat :=
  freshName
    (allNames body ++ allNames replacement ++ [name, parameter])

/--
Capture-avoiding substitution of a replacement for free occurrences of a
name. Bound occurrences are protected by their binder; conflicting binders
are alpha-renamed using a name fresh for both terms.
-/
def substitute (name : Nat) (replacement : LambdaTerm) :
    LambdaTerm → LambdaTerm
  | .var candidate =>
      if candidate == name then replacement else .var candidate
  | .app function argument =>
      .app (substitute name replacement function)
        (substitute name replacement argument)
  | .lam parameter body =>
      if parameter == name then
        .lam parameter body
      else if !(freeVariables body).contains name then
        .lam parameter body
      else if (freeVariables replacement).contains parameter then
        let fresh := freshSubstitutionName name replacement parameter body
        .lam fresh
          (substitute name replacement (renameBound parameter fresh body))
      else
        .lam parameter (substitute name replacement body)

/--
Full compatible beta reduction: a redex may contract at the root, in either
side of an application, or beneath an abstraction.
-/
inductive Beta : LambdaTerm → LambdaTerm → Prop where
  | contract {parameter body argument} :
      Beta (.app (.lam parameter body) argument)
        (substitute parameter argument body)
  | applicationFunction {function function' argument} :
      Beta function function' →
      Beta (.app function argument) (.app function' argument)
  | applicationArgument {function argument argument'} :
      Beta argument argument' →
      Beta (.app function argument) (.app function argument')
  | abstraction {parameter body body'} :
      Beta body body' →
      Beta (.lam parameter body) (.lam parameter body')

/-- The identity function applied to a free variable reduces to that variable. -/
theorem identity_application :
    Beta (.app (.lam 0 (.var 0)) (.var 1)) (.var 1) := by
  apply Beta.contract
  simp [substitute]

/-- The first beta step of a higher-order application substitutes a function. -/
theorem higher_order_application :
    Beta
      (.app
        (.lam 0 (.lam 1 (.app (.var 0) (.var 1))))
        (.lam 2 (.var 2)))
      (.lam 1 (.app (.lam 2 (.var 2)) (.var 1))) := by
  apply Beta.contract
  simp [substitute, freeVariables]

/-- A constant function discards its argument and returns its captured variable. -/
theorem constant_application :
    Beta
      (.app (.lam 0 (.var 1)) (.var 2))
      (.var 1) := by
  apply Beta.contract
  simp [substitute]

/-- Substitution alpha-renames a binder that would capture a free variable. -/
theorem substitution_avoids_capture :
    substitute 0 (.var 1)
      (.lam 1 (.app (.var 0) (.var 1))) =
      .lam 2 (.app (.var 1) (.var 2)) := by
  simp [substitute, freeVariables, allNames, freshName, renameBound]

/-- Substitution does not cross a binder for the substituted variable. -/
theorem substitution_respects_shadowing :
    substitute 0 (.var 1) (.lam 0 (.var 0)) =
      .lam 0 (.var 0) := by
  simp [substitute]

/-- The higher-order example can continue reducing beneath its returned abstraction. -/
theorem higher_order_application_continues :
    Beta
      (.lam 1 (.app (.lam 2 (.var 2)) (.var 1)))
      (.lam 1 (.var 1)) := by
  apply Beta.abstraction
  apply Beta.contract
  simp [substitute]


/--
Substituting a variable for itself leaves every lambda term unchanged.
This holds for arbitrary terms, including nested abstractions and applications.
-/
theorem substitute_variable_identity
    (name : Nat) (term : LambdaTerm) :
    substitute name (.var name) term = term := by
  induction term with
  | var candidate =>
      simp [substitute]
  | app function argument ihFunction ihArgument =>
      simp [substitute, ihFunction, ihArgument]
  | lam parameter body ihBody =>
      by_cases shadows : parameter = name
      · simp [substitute, shadows]
      · simp [substitute, shadows, freeVariables, ihBody]


/-- Folding `max` over a list never decreases its initial accumulator. -/
private theorem foldl_max_never_decreases
    (values : List Nat) (initial : Nat) :
    initial ≤ values.foldl max initial := by
  induction values generalizing initial with
  | nil =>
      simp
  | cons head rest ih =>
      rw [List.foldl_cons]
      exact Nat.le_trans (Nat.le_max_left _ _)
        (ih (max initial head))

/-- Every member of a list is bounded by its fold with `max`. -/
private theorem member_le_foldl_max
    (values : List Nat) (initial candidate : Nat)
    (member : candidate ∈ values) :
    candidate ≤ values.foldl max initial := by
  induction values generalizing initial candidate with
  | nil =>
      simp at member
  | cons head rest ih =>
      simp only [List.mem_cons] at member
      rcases member with candidateEq | member
      · subst candidate
        rw [List.foldl_cons]
        exact Nat.le_trans (Nat.le_max_right _ _)
          (foldl_max_never_decreases rest (max initial head))
      · rw [List.foldl_cons]
        exact ih (max initial head) member

/--
The fresh name chosen from a list is not already present in that list.
-/
theorem freshName_is_fresh (names : List Nat) :
    freshName names ∉ names := by
  intro member
  have bound := member_le_foldl_max names 0 (freshName names) member
  have freshUpper : names.foldl max 0 < freshName names := by
    simpa [freshName] using
      Nat.lt_succ_of_le (Nat.le_refl (names.foldl max 0))
  have contradiction :
      freshName names < freshName names :=
    Nat.lt_of_le_of_lt bound freshUpper
  exact Nat.lt_irrefl _ contradiction

/--
The replacement binder name is absent from every name in the body and
replacement, and differs from the name being substituted and the old binder.
-/
theorem freshSubstitutionName_is_fresh
    (name : Nat) (replacement : LambdaTerm)
    (parameter : Nat) (body : LambdaTerm) :
    freshSubstitutionName name replacement parameter body ∉
      allNames body ++ allNames replacement ++ [name, parameter] := by
  exact freshName_is_fresh _


/-- Lambda terms with bound-variable names removed. -/
inductive AlphaTerm where
  | bound (index : Nat)
  | free (name : Nat)
  | lam (body : AlphaTerm)
  | app (function argument : AlphaTerm)
  deriving DecidableEq, Repr

/--
Find the nearest enclosing binder for a name. The result is its de Bruijn
index, counting from the innermost binder.
-/
def boundIndex? (name : Nat) : List Nat → Option Nat
  | [] => none
  | parameter :: enclosing =>
      if name == parameter then
        some 0
      else
        (boundIndex? name enclosing).map Nat.succ

/-- Convert a named term to its alpha-normal representation. -/
def alphaNormalize (environment : List Nat) : LambdaTerm → AlphaTerm
  | .var name =>
      match boundIndex? name environment with
      | some index => .bound index
      | none => .free name
  | .lam parameter body =>
      .lam (alphaNormalize (parameter :: environment) body)
  | .app function argument =>
      .app (alphaNormalize environment function)
        (alphaNormalize environment argument)

/-- Two named terms are alpha-equivalent when their bound-name-free forms agree. -/
def AlphaEquivalent (left right : LambdaTerm) : Prop :=
  alphaNormalize [] left = alphaNormalize [] right

/-- Alpha-equivalence ignores a consistent change to a lambda binder name. -/
theorem alpha_equivalent_renamed_identity :
    AlphaEquivalent (.lam 0 (.var 0)) (.lam 42 (.var 42)) := by
  rfl

/-- Alpha-equivalence also respects renamed binders beneath nested abstractions. -/
theorem alpha_equivalent_renamed_nested_binders :
    AlphaEquivalent
      (.lam 0 (.lam 1 (.app (.var 0) (.var 1))))
      (.lam 42 (.lam 99 (.app (.var 42) (.var 99)))) := by
  rfl

/--
Alpha-normalization distinguishes a variable bound by an outer abstraction
from one bound by the immediately enclosing abstraction.
-/
theorem alpha_normalization_distinguishes_shadowing :
    alphaNormalize [] (.lam 0 (.lam 1 (.var 0))) ≠
      alphaNormalize [] (.lam 0 (.lam 1 (.var 1))) := by
  decide

/-- Alpha-equivalence is reflexive. -/
theorem AlphaEquivalent.refl (term : LambdaTerm) :
    AlphaEquivalent term term := by
  rfl

/-- Alpha-equivalence is symmetric. -/
theorem AlphaEquivalent.symm
    {left right : LambdaTerm} (equivalent : AlphaEquivalent left right) :
    AlphaEquivalent right left :=
  equivalent.symm

/-- Alpha-equivalence is transitive. -/
theorem AlphaEquivalent.trans
    {first second third : LambdaTerm}
    (firstSecond : AlphaEquivalent first second)
    (secondThird : AlphaEquivalent second third) :
    AlphaEquivalent first third :=
  firstSecond.trans secondThird


/--
Renaming the occurrences bound by an enclosing abstraction preserves the
bound-name-free representation whenever the new name is absent from the
renamed body. The environment accounts for any enclosing binders.
-/
private theorem alphaNormalize_renameBound
    (oldName newName : Nat) (environment : List Nat)
    (term : LambdaTerm)
    (fresh : newName ∉ allNames term) :
    alphaNormalize (oldName :: environment) term =
      alphaNormalize (newName :: environment)
        (renameBound oldName newName term) := by
  induction term generalizing environment with
  | var candidate =>
      by_cases oldMatch : candidate = oldName
      · subst candidate
        simp [alphaNormalize, renameBound, boundIndex?]
      · have newMatch : candidate ≠ newName := by
          intro equality
          subst candidate
          exact fresh (by simp [allNames])
        simp [alphaNormalize, renameBound, boundIndex?,
          oldMatch, newMatch]
  | lam parameter body ih =>
      have bodyFresh : newName ∉ allNames body := by
        intro member
        exact fresh (by simp [allNames, member])
      by_cases shadowed : parameter = oldName
      · subst parameter
        simp [alphaNormalize, renameBound, ih, bodyFresh]
      · simp [alphaNormalize, renameBound, shadowed, ih, bodyFresh]
  | app function argument ihFunction ihArgument =>
      have functionFresh : newName ∉ allNames function := by
        intro member
        exact fresh (by simp [allNames, member])
      have argumentFresh : newName ∉ allNames argument := by
        intro member
        exact fresh (by simp [allNames, member])
      simp [alphaNormalize, renameBound,
        ihFunction, ihArgument, functionFresh, argumentFresh]

/--
Alpha-renaming a binder to a name absent from its body preserves
alpha-equivalence. This is the equivalence used by capture-avoiding
substitution when it refreshes a conflicting binder.
-/
theorem alpha_equivalent_rename_fresh_binder
    (oldName newName : Nat) (body : LambdaTerm)
    (fresh : newName ∉ allNames body) :
    AlphaEquivalent
      (.lam oldName body)
      (.lam newName (renameBound oldName newName body)) := by
  change
    alphaNormalize [] (.lam oldName body) =
      alphaNormalize [] (.lam newName
        (renameBound oldName newName body))
  simp [alphaNormalize_renameBound oldName newName [] body fresh]


/-- The free variable names represented in a bound-name-free term. -/
def alphaFreeVariables : AlphaTerm → List Nat
  | .bound _ => []
  | .free name => [name]
  | .lam body => alphaFreeVariables body
  | .app function argument =>
      alphaFreeVariables function ++ alphaFreeVariables argument

/-- Free variables of a named term that are not bound by its environment. -/
def freeVariablesOutside (environment : List Nat) :
    LambdaTerm → List Nat
  | .var name =>
      if environment.contains name then [] else [name]
  | .lam parameter body =>
      freeVariablesOutside (parameter :: environment) body
  | .app function argument =>
      freeVariablesOutside environment function ++
        freeVariablesOutside environment argument

private theorem boundIndex?_isSome_iff_contains
    (name : Nat) (environment : List Nat) :
    (boundIndex? name environment).isSome = environment.contains name := by
  induction environment with
  | nil =>
      simp [boundIndex?]
  | cons parameter rest ih =>
      by_cases matches : name == parameter
      · simp [boundIndex?, matches]
      · simp [boundIndex?, matches, ih]

private theorem alphaFreeVariables_alphaNormalize
    (environment : List Nat) (term : LambdaTerm) :
    alphaFreeVariables (alphaNormalize environment term) =
      freeVariablesOutside environment term := by
  induction term generalizing environment with
  | var name =>
      cases bound : boundIndex? name environment with
      | none =>
          have absent : environment.contains name = false := by
            simpa [bound] using
              (boundIndex?_isSome_iff_contains name environment).symm
          simp [alphaNormalize, alphaFreeVariables,
            freeVariablesOutside, bound, absent]
      | some index =>
          have present : environment.contains name = true := by
            simpa [bound] using
              (boundIndex?_isSome_iff_contains name environment).symm
          simp [alphaNormalize, alphaFreeVariables,
            freeVariablesOutside, bound, present]
  | lam parameter body ih =>
      simp [alphaNormalize, alphaFreeVariables,
        freeVariablesOutside, ih]
  | app function argument ihFunction ihArgument =>
      simp [alphaNormalize, alphaFreeVariables, freeVariablesOutside,
        ihFunction, ihArgument]

private theorem freeVariablesOutside_eq_filter
    (environment : List Nat) (term : LambdaTerm) :
    freeVariablesOutside environment term =
      (freeVariables term).filter
        (fun name => !(environment.contains name)) := by
  induction term generalizing environment with
  | var name =>
      simp [freeVariablesOutside, freeVariables]
  | lam parameter body ih =>
      simp [freeVariablesOutside, freeVariables, ih,
        List.filter_filter, List.contains_cons]
  | app function argument ihFunction ihArgument =>
      simp [freeVariablesOutside, freeVariables,
        ihFunction, ihArgument, List.filter_append]

/--
Alpha-equivalent terms have the same ordered free-variable list. Bound
variable names may differ, but free names and their syntactic occurrence
order are preserved by alpha-normalization.
-/
theorem AlphaEquivalent.freeVariables_eq
    {left right : LambdaTerm}
    (equivalent : AlphaEquivalent left right) :
    freeVariables left = freeVariables right := by
  have normalizedFreeVariables :=
    congrArg alphaFreeVariables equivalent
  simpa [alphaFreeVariables_alphaNormalize,
    freeVariablesOutside_eq_filter] using normalizedFreeVariables


/--
Substituting for a variable that does not occur free in a term leaves the
term structurally unchanged. The substitution function avoids needless
alpha-renaming when a conflicting binder's body contains no target occurrence.
-/
theorem substitute_noop_when_variable_not_free
    (name : Nat) (replacement term : LambdaTerm)
    (notFree : name ∉ freeVariables term) :
    substitute name replacement term = term := by
  induction term with
  | var candidate =>
      have different : candidate ≠ name := by
        intro equality
        apply notFree
        simp [equality, freeVariables]
      simp [substitute, different]
  | app function argument ihFunction ihArgument =>
      have functionNotFree : name ∉ freeVariables function := by
        intro member
        apply notFree
        simp [freeVariables, member]
      have argumentNotFree : name ∉ freeVariables argument := by
        intro member
        apply notFree
        simp [freeVariables, member]
      simp [substitute, ihFunction functionNotFree,
        ihArgument argumentNotFree]
  | lam parameter body ihBody =>
      by_cases shadows : parameter = name
      · simp [substitute, shadows]
      · have bodyNotFree : name ∉ freeVariables body := by
          intro member
          apply notFree
          simp [freeVariables, List.mem_filter, member,
            show name ≠ parameter from Ne.symm shadows]
        simp [substitute, shadows, bodyNotFree]

end Tect.Universality
