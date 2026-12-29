# Code generation plugins

`tect gen` turns a design into code skeletons through a plugin: an executable named
`tect-gen-<language>`, on `PATH` or given with `--plugin`. A plugin can be written in any
language. It talks to Tect in JSON, so it needs no Tect library; Rust plugins can use the
[`tect-plugin`](../../plugin-api) crate, which has the message types. A complete example is
[`tect-gen-rust`](../../plugins/tect-gen-rust).

```
tect gen system.tect --lang rust -o ./out [--plugin path] [--option name=value] [--dry-run]
```

The plugin only says what each symbol looks like. Tect owns the files:

- Each unit is written under a link tag (see [TAGS.md](../links/TAGS.md)), so generated
  code is linked to the design from the start.
- A unit whose tag is already in the file is kept byte for byte. A missing unit is
  appended. Nothing is ever deleted or rewritten, so running `gen` again after editing
  the code or growing the design is safe.
- A kept function whose tag records an older contract is reported, not rewritten.
- Plugin paths must be relative and stay inside the output directory.

## Commands

Each command is one process: the plugin is started, answers, and exits. Failing to answer
within 60 seconds, a non-zero exit code or invalid JSON is an error that names the plugin.
Anything on stderr is shown to the user.

### `describe`

No input. Prints:

```json
{ "protocol": 1, "name": "tect-gen-go", "language": "go", "comment_prefix": "//",
  "options": [ { "name": "package", "description": "Go package name" } ] }
```

`protocol` must equal the version Tect speaks (1), or Tect refuses the plugin.
`comment_prefix` is the line-comment leader that Tect puts before `tect:` in tag lines.
`options` is optional.

### `generate`

Reads on stdin:

```json
{ "protocol": 1,
  "options": { "package": "demo" },
  "model": {
    "groups":    [ { "name": "Parsing", "docs": "Turns files into pages." } ],
    "artifacts": [ { "name": "Page", "kind": "variable", "docs": null } ],
    "functions": [ {
      "name": "Parse", "group": "Parsing", "docs": "Reads a page.",
      "inputs":  [ { "artifact": "Page", "collection": true } ],
      "expansion": [ { "zip": [ { "input": 0 }, { "input": 1 } ] } ],
      "outputs": [ [ { "artifact": "Doc", "collection": false } ],
                   [ { "artifact": "BadPage", "collection": false } ] ],
      "next": { "0": "Show" } } ] } }
```

- `kind` is `constant`, `variable` or `error`.
- `inputs` and `outputs` are in source order. `outputs` has one list per output branch
  (`>` and `|`); a branch may be empty.
- `collection` is true for `[Artifact]`.
- `expansion` says how collection inputs combine, over positions in `inputs`:
  `{"input": n}`, `{"product": [...]}` (every combination, `*`) and `{"zip": [...]}`
  (paired by position, `~`). Without it, several collection inputs are read as a product.
- The entry point `main` is not in the model: it has no code.
- Lists are sorted by name, so the same design gives the same request.

Prints:

```json
{ "files": [ {
    "path": "parsing/parse.go",
    "header": "package parsing\n",
    "units": [ { "kind": "function", "name": "Parse", "text": "func Parse(page []Page) ParseOutcome {\n\tpanic(\"todo\")\n}\n" } ] } ],
  "diagnostics": [ "Group 'X' has no functions." ] }
```

- `path` is relative to the output directory, with forward slashes, and unique in the response.
- `header` is written only when the file is created (package line, imports).
- `units` are in the order they should appear. `kind` is `function`, `artifact` or `group`,
  and `name` is the name in the design. `text` is the code of that symbol without the tag line;
  Tect adds the tag, including the contract fingerprint for functions.
- A symbol may be in the file of your choice, but give each (kind, name) once.
- `diagnostics` are messages shown to the person running `tect gen`.

## Writing a plugin

1. Answer `describe`.
2. Map each group, artifact and function to a file and a piece of code in `generate`.
3. Put the plugin on `PATH` as `tect-gen-<language>`, or pass `--plugin`.

Keep generated bodies obviously unfinished (`todo!()`, `panic("todo")`, `raise
NotImplementedError`), since Tect never touches the code after it is written. The
`tect-gen-rust` crate is a few hundred lines, tests included.
