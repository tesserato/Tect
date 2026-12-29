import LambdaCalculus.SubstitutionAlphaSourceCompatibility

namespace Tect.Universality

/-- Well-scopedness of a de Bruijn term relative to an outer binder depth. -/
def AlphaTermScoped (depth : Nat) : AlphaTerm → Prop
  | .bound index => index < depth
  | .free _ => True
  | .lam body => AlphaTermScoped (depth + 1) body
  | .app function argument =>
      AlphaTermScoped depth function ∧ AlphaTermScoped depth argument

/--
Shift bound indices at or above a cutoff. Indices bound inside the term are
left unchanged; indices referring to the surrounding environment are moved.
-/
def alphaShift (cutoff amount : Nat) : AlphaTerm → AlphaTerm
  | .bound index =>
      if cutoff ≤ index then .bound (index + amount) else .bound index
  | .free name => .free name
  | .lam body => .lam (alphaShift (cutoff + 1) amount body)
  | .app function argument =>
      .app (alphaShift cutoff amount function)
        (alphaShift cutoff amount argument)

/--
Eliminate the binder at the current local depth.

Indices below the local depth refer to binders inside the body and remain
unchanged. The index at the local depth refers to the eliminated binder and
is replaced by a lifted argument. Larger indices refer to the surrounding
environment and are decremented.
-/
def alphaInstantiateAt (baseDepth : Nat) (replacement : AlphaTerm) :
    Nat → AlphaTerm → AlphaTerm
  | localDepth, .bound index =>
      if index < localDepth then
        .bound index
      else if index = localDepth then
        alphaShift 0 localDepth replacement
      else
        .bound (index - 1)
  | _, .free name => .free name
  | localDepth, .lam body =>
      .lam (alphaInstantiateAt baseDepth replacement (localDepth + 1) body)
  | localDepth, .app function argument =>
      .app (alphaInstantiateAt baseDepth replacement localDepth function)
        (alphaInstantiateAt baseDepth replacement localDepth argument)

/-- Root-level instantiation in an otherwise empty outer environment. -/
def alphaInstantiate (replacement term : AlphaTerm) : AlphaTerm :=
  alphaInstantiateAt 0 replacement 0 term

/--
Map one free name to the de Bruijn index of an enclosing binder. The depth
tracks binders internal to the term being traversed.
-/
def alphaBindFree (name depth : Nat) : AlphaTerm → AlphaTerm
  | .bound index => .bound index
  | .free candidate =>
      if candidate == name then .bound depth else .free candidate
  | .lam body => .lam (alphaBindFree name (depth + 1) body)
  | .app function argument =>
      .app (alphaBindFree name depth function)
        (alphaBindFree name depth argument)

/-- Shifting preserves well-scopedness while increasing the available depth. -/
theorem alphaShift_preserves_scoped
    (cutoff amount depth : Nat) (term : AlphaTerm)
    (cutoffWithinDepth : cutoff ≤ depth)
    (scoped : AlphaTermScoped depth term) :
    AlphaTermScoped (depth + amount) (alphaShift cutoff amount term) := by
  induction term generalizing cutoff depth with
  | bound index =>
      by_cases shifted : cutoff ≤ index
      · simp [alphaShift, AlphaTermScoped, shifted]
        omega
      · simp [alphaShift, AlphaTermScoped, shifted]
        omega
  | free name =>
      simp [alphaShift, AlphaTermScoped]
  | lam body inductionHypothesis =>
      simp only [alphaShift, AlphaTermScoped]
      have result := inductionHypothesis (cutoff + 1) (depth + 1) (by omega) scoped
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using result
  | app function argument functionHypothesis argumentHypothesis =>
      simp only [alphaShift, AlphaTermScoped]
      exact
        ⟨functionHypothesis cutoff amount depth cutoffWithinDepth scoped.1,
          argumentHypothesis cutoff amount depth cutoffWithinDepth scoped.2⟩

/--
A term scoped at depth d contains no indices referring outside that depth.
Shifting above d therefore leaves it unchanged.
-/
theorem alphaShift_above_depth
    (depth amount : Nat) (term : AlphaTerm)
    (scoped : AlphaTermScoped depth term) :
    alphaShift depth amount term = term := by
  induction term generalizing depth with
  | bound index =>
      have indexBound : index < depth := by
        simpa [AlphaTermScoped] using scoped
      simp [alphaShift, Nat.not_le_of_gt indexBound]
  | free name =>
      rfl
  | lam body inductionHypothesis =>
      simp [alphaShift, inductionHypothesis (depth + 1) scoped]
  | app function argument functionHypothesis argumentHypothesis =>
      simp [alphaShift,
        functionHypothesis depth scoped.1,
        argumentHypothesis depth scoped.2]

/--
Rebasing an environment commutes with shifting. The cutoff ensures that
locally bound indices are preserved while environment indices are moved.
-/
theorem rebaseAlpha_alphaShift
    (environment : List Nat) (depth amount cutoff : Nat)
    (term : AlphaTerm) (cutoffWithinDepth : cutoff ≤ depth) :
    rebaseAlpha environment (depth + amount) (alphaShift cutoff amount term) =
      alphaShift cutoff amount (rebaseAlpha environment depth term) := by
  induction term generalizing depth cutoff with
  | bound index =>
      by_cases shifted : cutoff ≤ index
      · simp [alphaShift, rebaseAlpha, shifted]
      · simp [alphaShift, rebaseAlpha, shifted]
  | free name =>
      cases found : boundIndex? name environment with
      | none =>
          simp [alphaShift, rebaseAlpha, found]
      | some index =>
          have shifted : cutoff ≤ depth + index := by
            omega
          simp [alphaShift, rebaseAlpha, found, shifted,
            Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  | lam body inductionHypothesis =>
      simp only [rebaseAlpha, alphaShift]
      have result :=
        inductionHypothesis (depth + 1) amount (cutoff + 1) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using result
  | app function argument functionHypothesis argumentHypothesis =>
      simp only [rebaseAlpha, alphaShift]
      exact
        ⟨functionHypothesis depth amount cutoff cutoffWithinDepth,
          argumentHypothesis depth amount cutoff cutoffWithinDepth⟩

/--
Rebasing a de Bruijn substitution agrees with substituting in the rebased
environment. The extra outer binder on the body is removed by instantiation.
-/
theorem rebaseAlpha_alphaInstantiateAt
    (environment : List Nat) (baseDepth localDepth : Nat)
    (replacement term : AlphaTerm) :
    rebaseAlpha environment (baseDepth + localDepth)
        (alphaInstantiateAt baseDepth replacement localDepth term) =
      alphaInstantiateAt (baseDepth + environment.length)
        (rebaseAlpha environment baseDepth replacement) localDepth
        (rebaseAlpha environment (baseDepth + localDepth + 1) term) := by
  induction term generalizing localDepth with
  | bound index =>
      by_cases below : index < localDepth
      · simp [alphaInstantiateAt, rebaseAlpha, below]
      · by_cases equal : index = localDepth
        · subst index
          simp [alphaInstantiateAt, rebaseAlpha]
          exact rebaseAlpha_alphaShift environment baseDepth localDepth 0
            replacement (by omega)
        · have above : localDepth < index := by omega
          simp [alphaInstantiateAt, rebaseAlpha, below, equal, above]
          omega
  | free name =>
      cases found : boundIndex? name environment with
      | none =>
          simp [alphaInstantiateAt, rebaseAlpha, found]
      | some index =>
          have above : localDepth < baseDepth + localDepth + 1 + index := by
            omega
          simp [alphaInstantiateAt, rebaseAlpha, found, above]
          omega
  | lam body inductionHypothesis =>
      simp only [rebaseAlpha, alphaInstantiateAt]
      exact congrArg AlphaTerm.lam (inductionHypothesis (localDepth + 1))
  | app function argument functionHypothesis argumentHypothesis =>
      simp only [rebaseAlpha, alphaInstantiateAt]
      exact
        congrArg₂ AlphaTerm.app
          (functionHypothesis localDepth)
          (argumentHypothesis localDepth)

/-- A bound index returned by the environment lookup lies within that list. -/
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

/-- Alpha-normalization is well-scoped at the size of its environment. -/
theorem alphaNormalize_scoped
    (environment : List Nat) (term : LambdaTerm) :
    AlphaTermScoped environment.length (alphaNormalize environment term) := by
  induction term generalizing environment with
  | var name =>
      cases found : boundIndex? name environment with
      | none =>
          simp [alphaNormalize, AlphaTermScoped, found]
      | some index =>
          have indexBound :=
            boundIndex_some_lt_length name environment index found
          simp [alphaNormalize, AlphaTermScoped, found, indexBound]
  | lam parameter body inductionHypothesis =>
      simpa [alphaNormalize, AlphaTermScoped] using
        inductionHypothesis (parameter :: environment)
  | app function argument functionHypothesis argumentHypothesis =>
      exact
        ⟨functionHypothesis environment, argumentHypothesis environment⟩

/--
Instantiation preserves well-scopedness. The body contains one additional
binder beyond the surrounding environment, and the result does not.
-/
theorem alphaInstantiateAt_preserves_scoped
    (baseDepth : Nat) (replacement body : AlphaTerm)
    (replacementScoped : AlphaTermScoped baseDepth replacement)
    (localDepth : Nat)
    (bodyScoped : AlphaTermScoped (baseDepth + localDepth + 1) body) :
    AlphaTermScoped (baseDepth + localDepth)
      (alphaInstantiateAt baseDepth replacement localDepth body) := by
  induction body generalizing localDepth with
  | bound index =>
      by_cases below : index < localDepth
      · simp [alphaInstantiateAt, AlphaTermScoped, below]
        omega
      · by_cases equal : index = localDepth
        · subst index
          simp [alphaInstantiateAt]
          exact alphaShift_preserves_scoped 0 localDepth baseDepth replacement
            (by omega) replacementScoped
        · have above : localDepth < index := by omega
          simp [alphaInstantiateAt, AlphaTermScoped, below, equal, above]
          omega
  | free name =>
      simp [alphaInstantiateAt, AlphaTermScoped]
  | lam body inductionHypothesis =>
      simp only [alphaInstantiateAt, AlphaTermScoped]
      exact inductionHypothesis (localDepth + 1) (by omega)
  | app function argument functionHypothesis argumentHypothesis =>
      simp only [alphaInstantiateAt, AlphaTermScoped] at *
      exact
        ⟨functionHypothesis localDepth bodyScoped.1,
          argumentHypothesis localDepth bodyScoped.2⟩

/-- Root-level instantiation preserves well-scopedness. -/
theorem alphaInstantiate_preserves_scoped
    (depth : Nat) (replacement body : AlphaTerm)
    (replacementScoped : AlphaTermScoped depth replacement)
    (bodyScoped : AlphaTermScoped (depth + 1) body) :
    AlphaTermScoped depth (alphaInstantiate replacement body) := by
  exact alphaInstantiateAt_preserves_scoped depth replacement body
    replacementScoped 0 bodyScoped

@[simp]
theorem alphaShift_zero (term : AlphaTerm) :
    alphaShift 0 0 term = term := by
  induction term with
  | bound index =>
      simp [alphaShift]
  | free name =>
      rfl
  | lam body inductionHypothesis =>
      simp [alphaShift, inductionHypothesis]
  | app function argument functionHypothesis argumentHypothesis =>
      simp [alphaShift, functionHypothesis, argumentHypothesis]

@[simp]
theorem alphaInstantiate_bound_zero (replacement : AlphaTerm) :
    alphaInstantiate replacement (.bound 0) = replacement := by
  simp [alphaInstantiate, alphaInstantiateAt]

@[simp]
theorem alphaInstantiate_bound_succ
    (replacement : AlphaTerm) (index : Nat) :
    alphaInstantiate replacement (.bound (index + 1)) = .bound index := by
  simp [alphaInstantiate, alphaInstantiateAt]

/--
Rebasing a singleton environment is equivalent to binding its name in the
normalized term. This is the bridge from named binders to de Bruijn indices.
-/
theorem rebaseAlpha_singleton
    (name depth : Nat) (term : AlphaTerm) :
    rebaseAlpha [name] depth term = alphaBindFree name depth term := by
  induction term generalizing depth with
  | bound index =>
      rfl
  | free candidate =>
      simp [rebaseAlpha, alphaBindFree, boundIndex?]
  | lam body inductionHypothesis =>
      simp [rebaseAlpha, alphaBindFree, inductionHypothesis]
  | app function argument functionHypothesis argumentHypothesis =>
      simp [rebaseAlpha, alphaBindFree,
        functionHypothesis, argumentHypothesis]

/-- Normalizing beneath a new binder binds that name in the old normal form. -/
theorem alphaNormalize_singleton
    (name : Nat) (term : LambdaTerm) :
    alphaNormalize [name] term =
      alphaBindFree name 0 (alphaNormalize [] term) := by
  rw [alphaNormalize_append]
  exact rebaseAlpha_singleton name 0 (alphaNormalize [] term)

/--
Instantiating a binder after binding its name in a normalized term agrees
with substitution of that free name. The term must be scoped at its current
local depth so no unrelated outer index is eliminated.
-/
theorem alphaInstantiateAt_bindFree
    (name : Nat) (replacement term : AlphaTerm)
    (replacementScoped : AlphaTermScoped 0 replacement)
    (localDepth : Nat)
    (termScoped : AlphaTermScoped localDepth term) :
    alphaInstantiateAt 0 replacement localDepth
        (alphaBindFree name localDepth term) =
      alphaSubstitute name replacement term := by
  have shiftReplacement (depth : Nat) :
      alphaShift 0 depth replacement = replacement :=
    alphaShift_above_depth 0 depth replacement replacementScoped
  induction term generalizing localDepth with
  | bound index =>
      have indexBound : index < localDepth := by
        simpa [AlphaTermScoped] using termScoped
      simp [alphaBindFree, alphaInstantiateAt, alphaSubstitute, indexBound]
  | free candidate =>
      by_cases matches : candidate = name
      · simp [alphaBindFree, alphaInstantiateAt, alphaSubstitute,
          matches, shiftReplacement]
      · simp [alphaBindFree, alphaInstantiateAt, alphaSubstitute, matches]
  | lam body inductionHypothesis =>
      simp only [alphaBindFree, alphaInstantiateAt, alphaSubstitute]
      exact congrArg AlphaTerm.lam
        (inductionHypothesis (localDepth + 1) (by
          simpa [AlphaTermScoped] using termScoped))
  | app function argument functionHypothesis argumentHypothesis =>
      simp only [alphaBindFree, alphaInstantiateAt, alphaSubstitute]
      exact
        congrArg₂ AlphaTerm.app
          (functionHypothesis localDepth (by
            simpa [AlphaTermScoped] using termScoped.1))
          (argumentHypothesis localDepth (by
            simpa [AlphaTermScoped] using termScoped.2))

/--
Capture-avoiding named substitution corresponds exactly to de Bruijn
instantiation at the eliminated binder, even when the argument refers to
binders in the surrounding environment.
-/
theorem alphaNormalize_substitute_is_instantiate
    (name : Nat) (replacement term : LambdaTerm) :
    alphaNormalize [] (substitute name replacement term) =
      alphaInstantiate (alphaNormalize [] replacement)
        (alphaNormalize [name] term) := by
  rw [alphaNormalize_substitute_under_environment
    name replacement term [] (by simp) (by simp)]
  rw [alphaNormalize_singleton]
  symm
  exact alphaInstantiateAt_bindFree name
    (alphaNormalize [] replacement) (alphaNormalize [] term)
    (alphaNormalize_scoped [] replacement) 0
    (alphaNormalize_scoped [] term)

/--
Environment-parametric substitution correspondence. The outer environment
is retained by shifting inserted terms and decrementing indices beyond the
eliminated binder.
-/
theorem alphaNormalize_substitute_under_environment_deBruijn
    (name : Nat) (replacement term : LambdaTerm)
    (environment : List Nat) :
    alphaNormalize environment (substitute name replacement term) =
      alphaInstantiateAt environment.length
        (alphaNormalize environment replacement) 0
        (alphaNormalize (name :: environment) term) := by
  calc
    alphaNormalize environment (substitute name replacement term) =
        rebaseAlpha environment 0
          (alphaNormalize [] (substitute name replacement term)) := by
            exact alphaNormalize_append [] environment
              (substitute name replacement term)
    _ = rebaseAlpha environment 0
          (alphaInstantiate (alphaNormalize [] replacement)
            (alphaNormalize [name] term)) := by
              rw [alphaNormalize_substitute_is_instantiate]
    _ = alphaInstantiateAt environment.length
          (rebaseAlpha environment 0 (alphaNormalize [] replacement)) 0
          (rebaseAlpha environment 1 (alphaNormalize [name] term)) := by
            exact rebaseAlpha_alphaInstantiateAt environment 0 0
              (alphaNormalize [] replacement) (alphaNormalize [name] term)
    _ = alphaInstantiateAt environment.length
          (alphaNormalize environment replacement) 0
          (alphaNormalize (name :: environment) term) := by
            rw [← alphaNormalize_append [] environment replacement]
            rw [← alphaNormalize_append [name] environment term]

end Tect.Universality
