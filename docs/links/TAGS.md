# Linking code to the design

A link is a comment above the code, in any language:

```rust
// tect: function Parse #3fa91c20
fn parse(raw: RawFile) -> Result<Page, BadMarkdown> { ... }
```

```python
# tect: artifact Page
class Page: ...
```

Tect scans a source tree for these lines and compares them with the design. Nothing
else about the code is read, so the same check works for every language, and for code
that already exists.

## The tag

One line: a comment leader (up to four punctuation characters), `tect:`, a kind
(`function`, `artifact` or `group`), the name in the design, and optionally `#` and
eight hex digits.

- The name in the code does not have to match: `fn parse` can carry
  `// tect: function Parse`.
- Text after the tag on the same line is ignored, so `-->` and `*/` work.
- `tect:` after code on the same line, or in prose, is not a tag.
- Hidden files, files ignored by `.gitignore`, binary files and files over 1 MiB are
  skipped.

## The fingerprint

The hex digits record the contract of a function when the code was last reviewed: its
name, inputs (with `*` and `~`), and what it returns on each branch. Documentation and
`next` targets are not part of it. When the contract changes, the tag is reported as
out of date. A tag without a fingerprint is not checked for contract changes.

## Commands

```
tect check system.tect --links src --links lib   # design checks plus link findings
tect links system.tect src                        # one line per function, and its state
tect links system.tect src --accept --dry-run     # list tags whose contract changed
tect links system.tect src --accept               # record the current contract in them
```

`--accept` rewrites only the tag lines, keeps line endings, and writes each file in one
step. It is the only edit Tect makes to your code. Run it after reviewing the code.

## Findings

All are warnings; `--deny-warnings` makes them fail a CI run.

| Code | Meaning |
|---|---|
| `link-unmapped` | A function of the design has no tag. The entry point `main` has no code and is not expected to. |
| `link-orphan` | A tag names a function, artifact or group the design does not define. |
| `link-duplicate` | The same symbol is tagged twice. The first tag counts. |
| `link-outdated` | The contract changed after the tag was written. |

## Workflows

Existing code: add tags where the functions live, run `tect links` to see what is
missing, then `tect check --links` in CI.

New code: write the design first. `tect links` lists every function as unmapped, which
is the to-do list; tag each function as you implement it.
