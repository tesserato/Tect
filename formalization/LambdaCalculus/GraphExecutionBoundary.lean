import Tect.Semantics.Execution

namespace Tect.Universality

open Tect
open Tect.Semantics

/--
The branch layer of the current Tect semantics does not evaluate a predicate
to choose an output. Once a function's input contract has matched,
branchSuccessors constructs one successor for every declared branch.
-/
theorem branchSuccessors_preserves_branch_order
    (state : State) (function : FunctionDefinition)
    (branches : List OutputBranch) :
    (branchSuccessors state function branches).map Prod.snd = branches := by
  simp [branchSuccessors]

/-- Every declared output branch contributes exactly one branch successor. -/
theorem branchSuccessors_count
    (state : State) (function : FunctionDefinition)
    (branches : List OutputBranch) :
    (branchSuccessors state function branches).length = branches.length := by
  simp [branchSuccessors]

/--
The branch identities and order are independent of the runtime pool. The pool
changes each successor state, but it does not select which output branches
exist.
-/
theorem branchSuccessors_shape_independent_of_state
    (left right : State) (function : FunctionDefinition)
    (branches : List OutputBranch) :
    (branchSuccessors left function branches).map Prod.snd =
      (branchSuccessors right function branches).map Prod.snd := by
  simp [branchSuccessors]

/--
An explicit next continuation is followed directly. It is not a predicate
that chooses among output alternatives.
-/
theorem explicit_continuation_is_direct
    (program : Program) (state : State) (target : FunctionId)
    (outputs : List Token) :
    continueFromBranch program state
      { outputs := outputs, next := some target } =
      [{ control := ControlState.ready target, state := state }] := by
  rfl

end Tect.Universality
