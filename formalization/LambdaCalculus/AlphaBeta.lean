import LambdaCalculus.AlphaSubstitution

namespace Tect.Universality

/--
A beta-reduction relation over alpha-normalized terms.

The index records the size of the surrounding binder environment. A root
contraction instantiates the nearest binder, while abstraction contexts
increase the environment depth.
-/
inductive AlphaBeta : Nat → AlphaTerm → AlphaTerm → Prop where
  | contract {depth : Nat} {body argument : AlphaTerm} :
      AlphaBeta depth
        (.app (.lam body) argument)
        (alphaInstantiateAt depth argument 0 body)
  | applicationFunction {depth : Nat}
      {function function' argument : AlphaTerm} :
      AlphaBeta depth function function' →
      AlphaBeta depth
        (.app function argument)
        (.app function' argument)
  | applicationArgument {depth : Nat}
      {function argument argument' : AlphaTerm} :
      AlphaBeta depth argument argument' →
      AlphaBeta depth
        (.app function argument)
        (.app function argument')
  | abstraction {depth : Nat} {body body' : AlphaTerm} :
      AlphaBeta (depth + 1) body body' →
      AlphaBeta depth (.lam body) (.lam body')

/--
Every named beta step induces the corresponding de Bruijn beta step under
any outer binder environment.
-/
theorem beta_to_alphaBeta
    (environment : List Nat) {source target : LambdaTerm}
    (reduction : Beta source target) :
    AlphaBeta environment.length
      (alphaNormalize environment source)
      (alphaNormalize environment target) := by
  induction reduction generalizing environment with
  | contract =>
      rw [alphaNormalize_substitute_under_environment_deBruijn]
      exact AlphaBeta.contract
  | applicationFunction reduction inductionHypothesis =>
      simpa [alphaNormalize] using
        (AlphaBeta.applicationFunction (inductionHypothesis environment))
  | applicationArgument reduction inductionHypothesis =>
      simpa [alphaNormalize] using
        (AlphaBeta.applicationArgument (inductionHypothesis environment))
  | abstraction reduction inductionHypothesis =>
      simpa [alphaNormalize] using
        (AlphaBeta.abstraction
          (inductionHypothesis (parameter :: environment)))

end Tect.Universality
