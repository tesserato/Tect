# Build notes

The CI workflow generates `lake-manifest.json` with `lake update -R --keep-toolchain` before invoking `leanprover/lean-action`. The project has no external Lake dependencies, so the generated manifest is intentionally not committed.
