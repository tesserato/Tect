namespace Tect

/-- Stable identity of an artifact declaration. -/
abbrev ArtifactId := Nat

/-- Stable identity of a token occurrence in a contract or runtime pool. -/
abbrev TokenId := Nat

/-- Stable identity of a function definition. -/
abbrev FunctionId := Nat

/-- Stable identity of a logical group. -/
abbrev GroupId := Nat

/-- Stable identity of a source file in the resolved flow. -/
abbrev FileId := Nat

/-- The three artifact categories understood by Tect. -/
inductive ArtifactKind where
  | constant
  | variable
  | error
  deriving DecidableEq, BEq, Repr

/-- Cardinality attached to a token occurrence. -/
inductive Cardinality where
  | unitary
  | collection
  deriving DecidableEq, BEq, Repr

/--
A declaration of an artifact type.

The identifier, rather than the display name, is used when contracts are
matched. Names are retained for diagnostics and presentation.
-/
structure ArtifactDeclaration where
  id : ArtifactId
  name : String
  kind : ArtifactKind
  deriving DecidableEq, Repr

/-- A named logical grouping of function definitions. -/
structure GroupDefinition where
  id : GroupId
  name : String
  deriving DecidableEq, Repr

/--
A token occurrence in a function contract or execution pool.

Tect matches occurrences by `artifact`; `id` distinguishes occurrences,
and `cardinality` carries the unitary/collection information used by flow
expansion.
-/
structure Token where
  id : TokenId
  artifact : ArtifactId
  cardinality : Cardinality
  deriving DecidableEq, BEq, Repr

/--
A function contract.

`consumes` is the input list from Tect's current IR. Whether a matched input
is removed from the pool is determined by its artifact kind: variables and
errors are removed, while constants remain available. Each inner list in
`produces` is one alternative output branch.
-/
structure FunctionDefinition where
  id : FunctionId
  name : String
  group : Option GroupId := none
  consumes : List Token
  produces : List (List Token)
  deriving Repr

/-- One ordered flow invocation, retaining its source-file identity. -/
structure FlowStep where
  functionId : FunctionId
  fileId : FileId
  deriving DecidableEq, Repr

/--
The resolved, whole-program representation.

Imports are resolved before this representation is evaluated. The ordered
`flow` contains references to function definitions; a function definition
may therefore be invoked more than once.
-/
structure Program where
  artifacts : List ArtifactDeclaration
  groups : List GroupDefinition
  functions : List FunctionDefinition
  flow : List FlowStep
  deriving Repr

/--
The cumulative runtime pool.

- `available` contains all tokens not yet consumed, including leftovers
  from every earlier flow step.
- `expandedFunctions` records functions whose unitary input matched a
  collection token.
- `usedConstants` records constant occurrences that have been matched;
  constants remain in `available`, but are no longer reported as unused.
-/
structure State where
  available : List Token
  expandedFunctions : List FunctionId := []
  usedConstants : List TokenId := []
  deriving Repr

namespace Program

/-- Look up an artifact declaration by its stable identifier. -/
def findArtifact (program : Program) (id : ArtifactId) :
    Option ArtifactDeclaration :=
  program.artifacts.find? (fun artifact => artifact.id == id)

/-- Look up a function definition by its stable identifier. -/
def findFunction (program : Program) (id : FunctionId) :
    Option FunctionDefinition :=
  program.functions.find? (fun function => function.id == id)

/--
Structural validity conditions for the resolved program.

This checks unique declaration identifiers and ensures that every contract
and flow reference resolves. It intentionally does not attempt to reproduce
all parser and multi-file analyzer diagnostics.
-/
def WellFormed (program : Program) : Prop :=
  (program.artifacts.map (fun artifact => artifact.id)).Nodup ∧
  (program.groups.map (fun group => group.id)).Nodup ∧
  (program.functions.map (fun function => function.id)).Nodup ∧
  (∀ function ∈ program.functions,
    ∀ token ∈ function.consumes,
      (program.findArtifact token.artifact).isSome) ∧
  (∀ function ∈ program.functions,
    ∀ branch ∈ function.produces,
      ∀ token ∈ branch,
        (program.findArtifact token.artifact).isSome) ∧
  (∀ function ∈ program.functions,
    ∀ groupId,
      function.group = some groupId →
        (program.groups.any (fun group => group.id == groupId)) = true) ∧
  (∀ flowStep ∈ program.flow,
    (program.findFunction flowStep.functionId).isSome)

end Program
end Tect
