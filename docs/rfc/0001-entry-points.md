# 1. Entry points

## Problem
`main` is the one entry. Its outputs are the data the program starts with, which
fits "data first", but the name reads as programming, and a design with several
ways in (a CLI and a server, say) has to be several files or one artificial `main`.

## Today
```tect
function main
    > Request, Config
```

## Proposal
Keep `main` as the default entry. Allow other entries with a marker, each
checked and costed on its own:

```tect
entry function main
    > Config

entry function OnWebhook
    > Event, Config
```

`tect cases` and `tect cost` report per entry. A file with exactly one function
named `main` and no markers behaves as today, so nothing existing changes.

## Cost
A grammar keyword and a per-entry report. Imported files still cannot define
entries. If more than one entry shares functions, the report must say which entry
reaches which function.

## Open
Whether the marker replaces the `main` name (one rule, less to remember) or only
adds to it. Recommended: add, and let a lone `main` be implicit.
