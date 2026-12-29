# 6. Pinned scenarios

## Idea
A way to state a path the design must support, checked on every run:

```tect
scenario Happy: main -> Parse -> Render -> Write
```

If an edit makes the path impossible, `check` says which step broke.

## Status
Not proposed yet. `tect cases` now lists the ways a program can end with a
shortest path to each, which is most of what the idea was for. Use it for a
while. If people copy those lists into tests or notes, scenarios are wanted and
this should be reopened. If not, the language stays smaller without them.
