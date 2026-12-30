import Lake
open Lake DSL

package «tect-formalization» where
  version := v!"0.1.0"

@[default_target]
lean_lib Tect

@[default_target]
lean_lib TuringMachine where
  globs := #[.submodules `TuringMachine]

@[default_target]
lean_lib ComputationalUniversality where
  globs := #[.submodules `ComputationalUniversality]
