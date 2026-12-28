namespace Tect

/-- Stable identity of an artifact declaration. -/
abbrev ArtifactId := Nat
/-- Stable identity of an abstract artifact occurrence in a contract or analysis pool. -/
abbrev TokenId := Nat
/-- Stable identity of a function definition. -/
abbrev FunctionId := Nat
/-- Stable identity of a logical group. -/
abbrev GroupId := Nat
/-- Stable identity of a source file. -/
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

/-- A declaration of an artifact type. -/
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
An abstract artifact occurrence in a function contract or analysis pool.

Tect matches occurrences by `artifact`; `id` distinguishes occurrences,
and `cardinality` carries the unitary/collection information used by flow
expansion. The identity does not represent an artifact value.
-/
structure Token where
  id : TokenId
  artifact : ArtifactId
  cardinality : Cardinality
  deriving DecidableEq, BEq, Repr

/-- One alternative output branch and its optional control-flow target. -/
structure OutputBranch where
  outputs : List Token
  next : Option FunctionId := none
  deriving Repr

/--
A function contract. Each output branch is an alternative. Its optional
`next` target constrains control continuation for that branch; when absent,
eligible successors are inferred from the branch's outputs and consumers.
-/
structure FunctionDefinition where
  id : FunctionId
  name : String
  group : Option GroupId := none
  consumes : List Token
  produces : List OutputBranch
  deriving Repr

/--
The resolved, whole-program representation. Exactly one function is selected
as the root entry point by the source analyzer; there is no ordered flow list.
-/
structure Program where
  artifacts : List ArtifactDeclaration
  groups : List GroupDefinition
  functions : List FunctionDefinition
  entrypoint : FunctionId
  deriving Repr

/-- The abstract occurrence pool for one analyzed path. -/
structure State where
  available : List Token
  expandedFunctions : List FunctionId := []
  usedConstants : List TokenId := []
  /-- Next fresh occurrence identifier, strictly above initial input IDs. -/
  nextTokenId : TokenId := 0
  deriving Repr

/-- Whether analysis is ready to examine a function or has reached an outcome. -/
inductive ControlState where
  | ready (functionId : FunctionId)
  | completed
  | blocked (functionId : FunctionId)
  deriving DecidableEq, Repr

/-- One path in the graph-driven abstract analysis. -/
structure Configuration where
  control : ControlState
  state : State
  deriving Repr

/-- Bounded analysis distinguishes a settled frontier from a fuel-limited one. -/
inductive AnalysisResult where
  | settled (frontier : List Configuration)
  | incomplete (frontier : List Configuration)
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

Every referenced artifact, group, function successor, and the entry point
must resolve. The analyzer separately enforces source-level constraints such
as a root-file `main` definition and unique names.
-/
def WellFormed (program : Program) : Prop :=
  (program.artifacts.map (fun artifact => artifact.id)).Nodup ∧
  (program.groups.map (fun group => group.id)).Nodup ∧
  (program.functions.map (fun function => function.id)).Nodup ∧
  (program.findFunction program.entrypoint).isSome ∧
  (∀ function ∈ program.functions,
    ∀ token ∈ function.consumes,
      (program.findArtifact token.artifact).isSome) ∧
  (∀ function ∈ program.functions,
    ∀ branch ∈ function.produces,
      ∀ token ∈ branch.outputs,
        (program.findArtifact token.artifact).isSome) ∧
  (∀ function ∈ program.functions,
    ∀ branch ∈ function.produces,
      ∀ target, branch.next = some target →
        (program.findFunction target).isSome) ∧
  (∀ function ∈ program.functions,
    ∀ groupId,
      function.group = some groupId →
        (program.groups.any (fun group => group.id == groupId)) = true)

end Program
end Tect
