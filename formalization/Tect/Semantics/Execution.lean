import Tect.Core.Types

namespace Tect.Semantics

open Tect

/--
Find the declared kind of an artifact referenced by a token.
An unresolved artifact makes matching fail; well-formed programs rule this out.
-/
def artifactKind? (program : Program) (artifactId : ArtifactId) :
    Option ArtifactKind :=
  (program.findArtifact artifactId).map (fun artifact => artifact.kind)

/--
Match a function's inputs against the cumulative available pool.

The `used` accumulator prevents one available occurrence from satisfying two
inputs in the same function, including repeated constant inputs. Constants
remain in the pool after matching; variables and errors are removed.

The result contains the remaining pool, whether a collection-to-unitary match
triggered expansion, and the constant occurrence identifiers used.

If any input is unavailable, this function returns `none` and exposes no
partially modified state.
-/
def matchInputs (program : Program) :
    List Token → List Token → List TokenId →
      Option (List Token × Bool × List TokenId)
  | [], available, _ => some (available, false, [])
  | required :: remainingRequirements, available, used =>
      let candidate :=
        available.find? (fun actual =>
          actual.artifact == required.artifact &&
          !(used.contains actual.id))
      match candidate with
      | none => none
      | some actual =>
          match artifactKind? program actual.artifact with
          | none => none
          | some kind =>
              let remainingAvailable :=
                if kind == .constant then
                  available
                else
                  available.erase actual
              let triggersExpansion :=
                required.cardinality == .unitary &&
                actual.cardinality == .collection
              match matchInputs program remainingRequirements
                  remainingAvailable (actual.id :: used) with
              | none => none
              | some (finalAvailable, laterExpansion, constantsUsed) =>
                  let constantsUsed :=
                    if kind == .constant then
                      actual.id :: constantsUsed
                    else
                      constantsUsed
                  some
                    ( finalAvailable
                    , triggersExpansion || laterExpansion
                    , constantsUsed
                    )

/--
Add one output branch to the cumulative pool.

When the producing function has previously been expanded, its outputs are
represented as collections, matching the current engine's re-entry rule.
Existing tokens are never replaced by the new outputs.
-/
def produce (state : State) (function : FunctionDefinition)
    (outputs : List Token) : State :=
  let adjustedOutputs :=
    outputs.map (fun token =>
      if state.expandedFunctions.contains function.id then
        { token with cardinality := .collection }
      else
        token)
  { state with available := state.available ++ adjustedOutputs }

/--
Execute a function against one pool.

A successful function with no declared output branches has one successor
containing only the post-consumption pool. Otherwise, each declared output
branch creates an independent successor pool.

The function's expansion marker is recorded before outputs are added, so
outputs from the expansion-triggering invocation are collections.
-/
def executeFunction (program : Program) (state : State)
    (function : FunctionDefinition) : Option (List State) := do
  let (remaining, triggersExpansion, constantsUsed) ←
    matchInputs program function.consumes state.available []
  let expandedFunctions :=
    if triggersExpansion && !(state.expandedFunctions.contains function.id) then
      function.id :: state.expandedFunctions
    else
      state.expandedFunctions
  let nextState : State :=
    { available := remaining
      expandedFunctions := expandedFunctions
      usedConstants := constantsUsed ++ state.usedConstants }
  let outputBranches :=
    if function.produces.isEmpty then
      [[]]
    else
      function.produces
  pure (outputBranches.map (produce nextState function))

/--
Advance one pool through one function.

If the function cannot execute on this particular pool, that pool survives
unchanged. This is important when a flow step executes on some active pools
but not on others.
-/
def advance (program : Program) (state : State)
    (function : FunctionDefinition) : List State :=
  match executeFunction program state function with
  | none => [state]
  | some successors => successors

/-- Apply a flow reference to one pool. -/
def step (program : Program) (state : State)
    (functionId : FunctionId) : List State :=
  match program.findFunction functionId with
  | none => [state]
  | some function => advance program state function

/--
Evaluate an ordered flow over a collection of active pools.

Every step sees the complete state produced by all earlier steps. Tokens not
consumed by a function remain in that pool, and outputs are appended to it.
Alternative outputs fork the pool into independent successor states.
-/
def run (program : Program) : List State → List FunctionId → List State
  | states, [] => states
  | states, functionId :: remainingFlow =>
      let nextStates :=
        states.flatMap (fun state => step program state functionId)
      run program nextStates remainingFlow

end Tect.Semantics
