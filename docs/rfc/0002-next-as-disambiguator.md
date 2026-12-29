# 2. `next`

## Problem
`next` states control order. Tect infers order from data, so `next` is the one
construct that is control-first. In `examples/dsbg.tect` every `next` is already
implied by the data. It also makes cycles easy to write.

## Where it is genuinely needed
1. Several functions could take the same output and the author wants one.
2. Fixing a call order for code that will be generated later.

## Proposal
Keep `next`, as the exception:
- `tect check` warns `redundant-next` when removing it would not change which
  function runs next.
- The help text says why: the data already decides.
- Loops written with `next` stay a warning (`loop`) with an intended-repetition
  note, as now.

```tect
# before: the arrow adds nothing
function Parse File
    > Page next Render
function Render Page

# after the lint's advice
function Parse File
    > Page
function Render Page
```

## Cost
One more diagnostic and a check that compares the successor with and without the
clause. No grammar change. Authors lose nothing.

## Why not remove it
Case 1 has no other way to be said, and generated orchestration (RFC phase 4)
needs an order.
