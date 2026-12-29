# 5. Namespaces and groups

## Problem
- One namespace holds artifacts, groups and functions, so a variable and a
  function cannot share a name.
- Groups are flat, but programs are layered. A crate has modules.
- Groups are what code generation will turn into directories, so their shape
  matters more later.

## Proposal
1. **Qualified names** for imports: `import "storage.tect" as Storage`, then
   `Storage.Load`.
2. **Nested groups**: `group Database.Cache`, rendered and generated as a
   directory inside `Database`.
3. **Separate namespaces** for artifacts and functions is not recommended: it
   hides mistakes and `tect` suggestions rely on one name meaning one thing.

## Cost
Name resolution in the analyzer, the formatter and rename. Groups nested in
groups change the visual graph. None of it touches the engine.

## Order
Do after RFC 4 of the generation work if generation proves it needs nested
directories; until then flat groups are enough.
