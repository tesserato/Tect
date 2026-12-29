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

/--
Every alpha-normalized beta step can be realized from any named term that
normalizes to its source, provided the environment depth agrees.
-/
theorem alphaBeta_lifts_to_named
    {depth : Nat} {sourceAlpha targetAlpha : AlphaTerm}
    (reduction : AlphaBeta depth sourceAlpha targetAlpha) :
    ∀ (environment : List Nat),
      environment.length = depth →
      ∀ (source : LambdaTerm),
        alphaNormalize environment source = sourceAlpha →
        ∃ (target : LambdaTerm),
          Beta source target ∧
          alphaNormalize environment target = targetAlpha := by
  induction reduction with
  | contract =>
      intro environment environmentDepth source normalized
      cases source with
      | var name =>
          simp [alphaNormalize] at normalized
      | lam parameter body =>
          simp [alphaNormalize] at normalized
      | app function argument =>
          cases function with
          | var name =>
              simp [alphaNormalize] at normalized
          | app function argument =>
              simp [alphaNormalize] at normalized
          | lam parameter body =>
              simp only [alphaNormalize] at normalized
              injection normalized with functionNormalized argumentNormalized
              have bodyNormalized :
                  alphaNormalize (parameter :: environment) body =
                    _ := by
                injection functionNormalized
              refine ⟨substitute parameter argument body, Beta.contract, ?_⟩
              rw [alphaNormalize_substitute_under_environment_deBruijn]
              rw [environmentDepth, bodyNormalized, argumentNormalized]
  | applicationFunction step inductionHypothesis =>
      intro environment environmentDepth source normalized
      cases source with
      | var name =>
          simp [alphaNormalize] at normalized
      | lam parameter body =>
          simp [alphaNormalize] at normalized
      | app function argument =>
          simp only [alphaNormalize] at normalized
          injection normalized with functionNormalized argumentNormalized
          obtain ⟨targetFunction, functionReduction, targetFunctionNormalized⟩ :=
            inductionHypothesis environment environmentDepth
              function functionNormalized
          refine ⟨.app targetFunction argument,
            Beta.applicationFunction functionReduction, ?_⟩
          simp [alphaNormalize, targetFunctionNormalized, argumentNormalized]
  | applicationArgument step inductionHypothesis =>
      intro environment environmentDepth source normalized
      cases source with
      | var name =>
          simp [alphaNormalize] at normalized
      | lam parameter body =>
          simp [alphaNormalize] at normalized
      | app function argument =>
          simp only [alphaNormalize] at normalized
          injection normalized with functionNormalized argumentNormalized
          obtain ⟨targetArgument, argumentReduction, targetArgumentNormalized⟩ :=
            inductionHypothesis environment environmentDepth
              argument argumentNormalized
          refine ⟨.app function targetArgument,
            Beta.applicationArgument argumentReduction, ?_⟩
          simp [alphaNormalize, functionNormalized, targetArgumentNormalized]
  | abstraction step inductionHypothesis =>
      intro environment environmentDepth source normalized
      cases source with
      | var name =>
          simp [alphaNormalize] at normalized
      | app function argument =>
          simp [alphaNormalize] at normalized
      | lam parameter body =>
          simp only [alphaNormalize] at normalized
          injection normalized with bodyNormalized
          have extendedDepth :
              (parameter :: environment).length = depth + 1 := by
            simp [environmentDepth]
          obtain ⟨targetBody, bodyReduction, targetBodyNormalized⟩ :=
            inductionHypothesis (parameter :: environment) extendedDepth
              body bodyNormalized
          refine ⟨.lam parameter targetBody,
            Beta.abstraction bodyReduction, ?_⟩
          simpa [alphaNormalize, targetBodyNormalized]

end Tect.Universality
