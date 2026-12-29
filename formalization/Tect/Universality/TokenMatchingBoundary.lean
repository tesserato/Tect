import Tect.Semantics.Execution

namespace Tect.Universality

open Tect
open Tect.Semantics

/--
An empty input contract always matches. Its success is independent of the
available token pool and of the program's artifact declarations.
-/
theorem empty_input_contract_always_matches
    (program : Program) (available : List Token) (used : List TokenId) :
    matchInputs program [] available used = some (available, false, []) := by
  rfl

/--
A function with no required inputs is always eligible for inferred
continuation, regardless of which tokens are present.
-/
theorem empty_contract_always_executable
    (program : Program) (state : State) (function : FunctionDefinition)
    (empty : function.consumes = []) :
    canExecute program state function = true := by
  simp [canExecute, empty, matchInputs]

/--
A non-empty input contract cannot match an empty token pool. In particular,
absence of an artifact cannot itself satisfy a positive input requirement.
-/
theorem nonempty_contract_fails_on_empty_pool
    (program : Program) (required : Token) (remaining : List Token)
    (used : List TokenId) :
    matchInputs program (required :: remaining) [] used = none := by
  simp [matchInputs]

/--
The input matcher searches for an occurrence of the required artifact before
checking its declaration kind or recursing. If the pool is empty, it has no
negative/absence branch that can produce a successful match.
-/
theorem missing_first_requirement_blocks_match
    (program : Program) (required : Token) (remaining : List Token)
    (used : List TokenId) :
    matchInputs program (required :: remaining) [] used = none :=
  nonempty_contract_fails_on_empty_pool program required remaining used

end Tect.Universality
