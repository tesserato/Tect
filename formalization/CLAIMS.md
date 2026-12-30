# Claims

What the Lean development and the Rust engine are, and are not, claimed to guarantee.
Statements here summarize the track READMEs; the Lean files are the source of truth.
Semantics: the graph-execution line (a `main` entry point, continuations inferred from data).

## Proved in Lean (abstract model)

| Claim | Where |
|---|---|
| Matching, production, branching and bounded execution have the properties listed in the core layout | `Tect/Properties/Execution.lean` |
| Cost recursion: with `cost f = apps f + max over branches of (sum of successors' costs)`, no execution applies more functions than `cost entry`. Alternatives take the maximum, functions after one branch add | `Tect/Properties/CostBound.lean` |
| Big-O report: costs are monotone in every size; the report's leading terms bound the cost up to the sum of the coefficients, with every empty collection read as one member | `Tect/Properties/CostGrowth.lean` |
| Expansion counts: for `*`, `~`, grouped `(A ~ B) * C` and nested expansion, the number of enumerated combinations equals the size polynomial (zip needs equal sizes); the product case is the existing Cartesian count | `Tect/Semantics/ExpansionCount.lean` |
| `combine.rs` is correct: `count` equals the number of enumerated combinations, `at` returns exactly the combination at each index (mixed-radix decoding, last operand fastest), `prune` keeps exactly the expanding inputs in order, `symbolic` evaluates to `count`. Overflow of `usize` is not modelled; a zip must have at least one operand | `Tect/Refinement/Combine.lean` |
| Consume-once: the functions after a branch fire in order, and firing stalls exactly when one function alone needs more than the pool holds (`blocked`) or the conflict check reports a conflict. A pairwise check would miss three consumers of two occurrences | `Tect/Semantics/Consume.lean` |
| A two-counter machine and its abstract graph encoding agree step by step and for finite fuel | `TuringMachine/CounterMachineEncoding.lean` |
| For an extended semantics with absence guards, a two-counter machine compiles to a guarded architecture with exact step correspondence | `ComputationalUniversality/CounterMachineCompilation.lean` |

## Assumed, not proved here

- Two-counter machines are Turing complete (cited, not re-proved).
- Seed-uniqueness of the entry contract's occurrence IDs, in addition to `Program.WellFormed`, for the concrete-to-count bridge.

## Not claimed

- **Turing-completeness of Tect.** The language has no zero-test, so it is not expected to be Turing complete. Branch guards (`when absent` / `when present`) and branch `consume` clauses briefly existed in the parser and engine and were removed again; the universality track studies such an extension but it is not part of the language.
- **The consume-once rule inside the full engine.** `Consume.lean` models the conflict check over occurrence counts, not the token pool, matching, expansion or provenance. The Rust check is tied to it by `server/src/tests/flow.rs`. The `*` / `~` operators are modelled for counting and enumeration only, not for execution.
- **That the Rust cost report equals the Lean bound.** The Lean cost lemmas are over `Nat` valuations of the polynomials, with the graph given abstractly. That the Rust polynomials evaluate to those values (termwise maximum at least the pointwise one, exact big-integer coefficients) is covered by the differential tests in `server/src/tests/cost_soundness.rs`, not proved.
- **That the Rust engine realizes the Lean semantics.** The refinement covers only the single-input matcher (`Tect/Refinement/RustEngine.lean`).
- **That the parser produces the Lean `Program`.**
- **Decidability or complexity of the checker.** Not yet stated (planned).
- **That Tect can model any architecture.** Expressiveness for real systems is assessed by case studies, not by a universality theorem; see `SUGGESTIONS.md` on the `suggestions` branch.

## Linking code to the design

The link tags, fingerprints and `check --links` are engineering features of the Rust tool. They are tested, not formalised: they say which names match, not that the code behaves as the contract says.

## Cost of adding absence guards

Absence guards (inhibitor arcs) would make the model universal. They are not in the language, because reachability-style questions about a program would then be undecidable in general (the two-counter compilation above is exactly such a reduction), and exact answers, including exact cost, could not be promised. Any future proposal to add them must weigh that cost.
