import Tect.Core.Types

namespace Tect.Semantics

open Tect

/-- Find the declared kind of an artifact referenced by a token. -/
def artifactKind? (program : Program) (artifactId : ArtifactId) :
    Option ArtifactKind :=
  (program.findArtifact artifactId).map (fun artifact => artifact.kind)

/--
The abstract pool effect of matching one artifact occurrence.

Constants are read-only: they remain in the pool. Variables and errors are
consumable: one matching occurrence is erased.
-/
def consumeMatched (kind : ArtifactKind) (available : List Token)
    (actual : Token) : List Token :=
  if kind == .constant then available else available.erase actual

/-- Matching a constant never changes the available pool. -/
theorem consumeMatched_constant (available : List Token) (actual : Token) :
    consumeMatched .constant available actual = available := by
  simp [consumeMatched]

/-- Matching a variable applies exactly one list erasure. -/
theorem consumeMatched_variable (available : List Token) (actual : Token) :
    consumeMatched .variable available actual = available.erase actual := by
  simp [consumeMatched]

/-- Matching an error applies exactly one list erasure. -/
theorem consumeMatched_error (available : List Token) (actual : Token) :
    consumeMatched .error available actual = available.erase actual := by
  simp [consumeMatched]

/--
Match a function's inputs against the available abstract occurrence pool.

The `used` accumulator prevents one available occurrence from satisfying two
inputs, including repeated constant inputs. Constants remain in the pool after
matching; variables and errors are removed. A failed match exposes no partial
state.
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
                consumeMatched kind available actual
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
When a function has previously been expanded, outputs from later invocations
are marked as collections. This preserves Tect's cardinality/expansion
semantics; it is not a general-purpose list type.
-/
def adjustedOutputs (state : State) (function : FunctionDefinition)
    (outputs : List Token) : List Token :=
  outputs.map (fun token =>
    if state.expandedFunctions.contains function.id then
      { token with cardinality := .collection }
    else
      token)

/--
Assign fresh abstract occurrence IDs to one logical application's outputs.
Contract token IDs identify declaration slots; analysis occurrence IDs
distinguish separately produced occurrences and are not artifact values.
-/
def freshenOutputs (nextId : TokenId) : List Token → List Token
  | [] => []
  | token :: rest =>
      { token with id := nextId } :: freshenOutputs (nextId + 1) rest

/-- Largest abstract occurrence ID plus one, used to seed fresh output IDs. -/
def nextTokenIdAfter (tokens : List Token) : TokenId :=
  tokens.foldl (fun nextId token => max nextId (token.id + 1)) 0

/-- Add one branch's outputs to an abstract path pool with fresh occurrence IDs. -/
def produce (state : State) (function : FunctionDefinition)
    (outputs : List Token) : State :=
  let freshOutputs := freshenOutputs state.nextTokenId outputs
  { state with
    available := state.available ++ adjustedOutputs state function freshOutputs
    nextTokenId := state.nextTokenId + outputs.length }

/-- Produce independent successor pools, retaining each branch's control target. -/
def branchSuccessors (state : State) (function : FunctionDefinition)
    (branches : List OutputBranch) : List (State × OutputBranch) :=
  branches.map (fun branch => (produce state function branch.outputs, branch))

/-- Analyze a function contract and produce one successor per output branch. -/
def executeFunction (program : Program) (state : State)
    (function : FunctionDefinition) :
    Option (List (State × OutputBranch)) := do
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
      usedConstants := constantsUsed ++ state.usedConstants
      nextTokenId := state.nextTokenId }
  let outputBranches :=
    if function.produces.isEmpty then
      [{ outputs := [], next := none }]
    else
      function.produces
  pure (branchSuccessors nextState function outputBranches)

/--
A data dependency exists when at least one artifact produced on this branch
is consumed by the destination function. This static relation is independent
of declaration order.
-/
def hasDataDependency (branch : OutputBranch)
    (destination : FunctionDefinition) : Bool :=
  branch.outputs.any (fun output =>
    destination.consumes.any (fun requirement =>
      output.artifact == requirement.artifact))

/-- Whether a destination's complete input contract can be matched in a pool. -/
def canExecute (program : Program) (state : State)
    (function : FunctionDefinition) : Bool :=
  match matchInputs program function.consumes state.available [] with
  | none => false
  | some _ => true

/--
Select continuations for one successful output branch.

An explicit branch target constrains control continuation. Without one, all
functions that both consume an artifact from this branch and can satisfy
their complete input contract become possible successors.
-/
def continueFromBranch (program : Program) (state : State)
    (branch : OutputBranch) : List Configuration :=
  match branch.next with
  | some target =>
      [{ control := .ready target, state := state }]
  | none =>
      let destinations := program.functions.filter (fun candidate =>
        hasDataDependency branch candidate &&
        canExecute program state candidate)
      if destinations.isEmpty then
        [{ control := .completed, state := state }]
      else
        destinations.map (fun candidate =>
          { control := .ready candidate.id, state := state })

/-- One graph-driven transition for one abstract analysis path. -/
def stepConfiguration (program : Program)
    (configuration : Configuration) : List Configuration :=
  match configuration.control with
  | .completed => [configuration]
  | .blocked _ => [configuration]
  | .ready functionId =>
      match program.findFunction functionId with
      | none =>
          [{ control := .blocked functionId, state := configuration.state }]
      | some function =>
          match executeFunction program configuration.state function with
          | none =>
              [{ control := .blocked functionId, state := configuration.state }]
          | some successors =>
              successors.flatMap (fun (nextState, branch) =>
                continueFromBranch program nextState branch)

/-- The initial abstract pool is seeded only from the `main` input contract. -/
def initialConfiguration (program : Program) : Configuration :=
  match program.findFunction program.entrypoint with
  | none =>
      { control := .blocked program.entrypoint, state := { available := [] } }
  | some entry =>
      { control := .ready program.entrypoint
        state :=
          { available := entry.consumes
            nextTokenId := nextTokenIdAfter entry.consumes } }

/-- Advance every active configuration by one graph transition. -/
def stepMany (program : Program) (frontier : List Configuration) :
    List Configuration :=
  frontier.flatMap (stepConfiguration program)

/--
Explore all graph paths for at most `fuel` transitions. Completed and blocked
paths remain in the frontier; cycles remain ready and therefore cannot be
mistaken for successful completion.
-/
def runFuel (program : Program) : Nat → List Configuration → List Configuration
  | 0, frontier => frontier
  | fuel + 1, frontier => runFuel program fuel (stepMany program frontier)

/-- Whether an abstract analysis path is settled (completed or blocked). -/
def isSettled (configuration : Configuration) : Bool :=
  match configuration.control with
  | .ready _ => false
  | .completed | .blocked _ => true

/--
Run bounded architectural analysis. `incomplete` means at least
one path still has a ready function when the analysis budget is exhausted. It
is not a claim about component execution or program termination.
-/
def runBounded (program : Program) (fuel : Nat) : AnalysisResult :=
  let frontier := runFuel program fuel [initialConfiguration program]
  if frontier.all isSettled then
    .settled frontier
  else
    .incomplete frontier

/-- Zero fuel leaves the supplied execution frontier unchanged. -/
theorem runFuel_zero (program : Program) (frontier : List Configuration) :
    runFuel program 0 frontier = frontier := by
  rfl

/-- A completed configuration is stable under graph execution. -/
theorem completed_configuration_is_stable
    (program : Program) (state : State) :
    stepConfiguration program { control := .completed, state := state } =
      [{ control := .completed, state := state }] := by
  rfl

/-- A blocked configuration is stable under graph execution. -/
theorem blocked_configuration_is_stable
    (program : Program) (state : State) (functionId : FunctionId) :
    stepConfiguration program
      { control := .blocked functionId, state := state } =
      [{ control := .blocked functionId, state := state }] := by
  rfl

end Tect.Semantics
