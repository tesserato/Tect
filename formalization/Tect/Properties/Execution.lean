import Tect.Semantics.Execution

namespace Tect.Properties

open Tect
open Tect.Semantics

/--
Appending an output branch never discards a token already in the pool.

This is the basic leftover-token guarantee: a function only removes tokens
during input matching; production itself is additive.
-/
theorem produce_preserves_existing_tokens
    (state : State) (function : FunctionDefinition) (outputs : List Token)
    (token : Token) (available : token ∈ state.available) :
    token ∈ (produce state function outputs).available := by
  simp [produce, available]

/--
A failed function attempt leaves the pool unchanged.

The evaluator can therefore retain a pool when a particular ordered flow step
cannot run on it.
-/
theorem failed_execution_preserves_pool
    (program : Program) (state : State) (function : FunctionDefinition)
    (failed : executeFunction program state function = none) :
    advance program state function = [state] := by
  simp [advance, failed]

/-- Evaluating an empty flow leaves the supplied active pools unchanged. -/
theorem empty_flow_preserves_states
    (program : Program) (states : List State) :
    run program states [] = states := by
  rfl

end Tect.Properties
