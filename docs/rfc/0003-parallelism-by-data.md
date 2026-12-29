# 3. Parallelism by data

Replaces the earlier "joins" and "read without consuming" proposals.

## The rule this builds on
A variable or error is consumed once (implemented: two functions taking the same
token from one branch is a `conflict`). Constants are never consumed. A choice is
written as alternative output branches.

## What follows
- **Parallel by data.** Two functions whose inputs do not overlap, fed by the same
  output, can run in parallel. Nothing else is needed to say so; the data shows it.
  `tect check` could report these groups (`Auth || CallModel`).
- **Join.** A function that takes results of several parallel branches is a barrier:
  it runs when all of them are available. Today each successor runs in its own
  execution, so such a function is reported blocked although every input is
  produced (`Serve User, Reply` with `User` from `Auth` and `Reply` from
  `CallModel`). The design is natural and the error is false. Needs a decision on
  errors in one branch while the other succeeds.
- **`read`.** A non-consuming input (`function B read Config`) creates no conflict
  and no ordering, so readers stay parallel with each other and with unrelated
  work. Constants are the special case already supported. Proposed for shared data
  that is not constant; not for errors.

## Cost
Joins change the engine state (the pool is per execution today), the merge key and
`SEMANTICS.md`; the Lean model has no joins. Report-only parallel groups cost far
less and can come first.

## Order
1. Parallel-group report (no semantic change).
2. Join semantics.
3. `read`.
