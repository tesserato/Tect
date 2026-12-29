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
Eliminate the nearest enclosing binder by substituting its argument.

Under each nested abstraction, the replacement is shifted so that references
to the surrounding environment remain bound to the same enclosing variables.
Indices referring to the eliminated binder are replaced; indices referring
past it are decremented.
-/
def alphaInstantiate (replacement : AlphaTerm) : AlphaTerm → AlphaTerm
  | .bound 0 => replacement
  | .bound (index + 1) => .bound index
  | .free name => .free name
  | .lam body =>
      .lam (alphaInstantiate (alphaShift 0 1 replacement) body)
  | .app function argument =>
      .app (alphaInstantiate replacement function)
        (alphaInstantiate replacement argument)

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
      exact inductionHypothesis (cutoff + 1) (depth + 1)
        (by omega) scoped
  | app function argument functionHypothesis argumentHypothesis =>
      simp only [alphaShift, AlphaTermScoped]
      exact
        ⟨functionHypothesis cutoff amount depth cutoffWithinDepth scoped.1,
          argumentHypothesis cutoff amount depth cutoffWithinDepth scoped.2⟩

/--
Instantiation is well-scoped: substituting a term scoped at depth d into
a body scoped at depth d + 1 produces a term scoped at depth d.
-/
theorem alphaInstantiate_preserves_scoped
    (depth : Nat) (replacement body : AlphaTerm)
    (replacementScoped : AlphaTermScoped depth replacement)
    (bodyScoped : AlphaTermScoped (depth + 1) body) :
    AlphaTermScoped depth (alphaInstantiate replacement body) := by
  induction body generalizing depth replacement with
  | bound index =>
      cases index with
      | zero =>
          simpa [alphaInstantiate] using replacementScoped
      | succ index =>
          have indexScoped : index + 1 < depth + 1 := by
            simpa [AlphaTermScoped] using bodyScoped
          simp [alphaInstantiate, AlphaTermScoped]
          omega
  | free name =>
      simp [alphaInstantiate, AlphaTermScoped]
  | lam body inductionHypothesis =>
      simp only [alphaInstantiate, AlphaTermScoped]
      apply inductionHypothesis (depth + 1)
        (alphaShift 0 1 replacement)
      · exact alphaShift_preserves_scoped 0 1 depth replacement
          (by omega) replacementScoped
      · exact bodyScoped
  | app function argument functionHypothesis argumentHypothesis =>
      simp only [alphaInstantiate, AlphaTermScoped] at *
      exact
        ⟨functionHypothesis depth replacementScoped bodyScoped.1,
          argumentHypothesis depth replacementScoped bodyScoped.2⟩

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
  rfl

@[simp]
theorem alphaInstantiate_bound_succ
    (replacement : AlphaTerm) (index : Nat) :
    alphaInstantiate replacement (.bound (index + 1)) = .bound index := by
  rfl

end Tect.Universality
