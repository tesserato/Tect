# 4. Read without consuming

## Problem
An input is consumed, so a second function that needs the same data cannot run
unless something produces it again. `Config` is a constant for this reason.
Shared data that is not constant (a parsed config, an open connection) has to be
passed on by every function, which clutters the outputs.

```tect
function LoadConfig
    > Config
function A Config
    > Config, Result      # has to hand it back
function B Config
    > Other
```

## Proposal
A marker on an input that reads without consuming:

```tect
function B read Config
    > Other
```

A reader needs the data present and leaves it. Checks stay the same: it still
has to be produced somewhere, and it is reported blocked otherwise.

## Cost
A keyword, a flag on the input, a small change in consumption, and one more way
to be wrong (a reader that runs before the producer). The cost report is
unchanged. Constants remain the simple case; this covers the non-constant one.

## Open
Whether `read` is allowed on errors. Recommended: no.
