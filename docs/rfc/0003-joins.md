# 3. Joins of parallel results

## Problem
When a function's output feeds two functions, each runs as a separate execution
with its own copy of the data. A function that needs the results of both never
sees them together.

```tect
function main
    > Req, Config
function Auth Req
    > User
function CallModel Config
    > Reply
function Serve User, Reply
    > Reply
```

`tect check` says `Serve` is blocked: `Reply` is missing. Both inputs are
produced, but in different executions. The author meant "wait for both".

## Why it matters
Two things that happen side by side and are then combined is how most programs
look. The current reading makes the natural design a false error.

## Options
A. **Join by data.** Executions that came from one origin continue as one pool when
   a function needs tokens from several of them. Closest to the dataflow idea.
B. **Explicit join.** A `join` marker on the consumer. Clear, but it is
   control-first again.
C. **Leave it.** Document that a function runs in one chain of data.

## Recommendation
A, bounded: join only branches that came from the same function's non-error
outputs. It needs a change to the engine's state (the pool is per execution
today) and a decision about errors in one branch while the other succeeds.

## Cost
The largest of these proposals. It changes the semantics file and the merge
key (`MergeKey`), and the Lean model would need a note that it does not cover
joins. Decide before building anything that relies on the current behaviour.
