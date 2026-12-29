# Claims

What the Lean development and the Rust engine are, and are not, claimed to guarantee.
Statements here summarize the track READMEs; the Lean files are the source of truth.
Semantics: the graph-execution line (a `main` entry point, continuations inferred from data).

## Proved in Lean (abstract model)

| Claim | Where |
|---|---|
| Matching, production, branching and bounded execution have the properties listed in the core layout | `Tect/Properties/Execution.lean` |
| For well-formed programs, finite ready-to-ready count-graph paths correspond exactly to finite phase-net paths | `LambdaCalculus/CountNetPathCompleteness.lean` and neighbours |
| Concrete bounded frontiers refine their count-only projections, when the seed occurrence IDs are unique | `LambdaCalculus/ConcreteCountNetSimulation.lean` |
| The executable phase net has finite places and control, unbounded counts and monotone arcs | `LambdaCalculus/CountNetMonotonicity.lean` |
| No positive input contract implements an exact absence guard | `LambdaCalculus/PositiveGuardBoundary.lean` |
| No count-vector encoding in the stated class implements the Church zero-test | `LambdaCalculus/ChurchZeroTestBoundary.lean` |
| Site-only and adjacency-based closure layouts cannot represent captured environments | `LambdaCalculus/ClosureEncodingBoundary.lean` |
| Beta reduction is alpha-invariant | `LambdaCalculus/BetaAlphaCompatibility.lean` |
| A two-counter machine and its abstract graph encoding agree step by step and for finite fuel | `TuringMachine/CounterMachineEncoding.lean` |
| For an extended semantics with absence guards, a two-counter machine compiles to a guarded architecture with exact step correspondence | `ComputationalUniversality/CounterMachineCompilation.lean` |

## Assumed, not proved here

- Two-counter machines are Turing complete (cited, not re-proved).
- Seed-uniqueness of the entry contract's occurrence IDs, in addition to `Program.WellFormed`, for the concrete-to-count bridge.

## Not claimed

- **Turing-completeness of the checker's guarantees.** The core matching semantics has no zero-test (see the boundary results above). Branch guards (`when absent` / `when present`) are, however, parsed and executed by the engine (commit `b929cac`), and the universality track compiles two-counter machines to exactly such guards. A program can therefore encode arbitrary computation, so the analysis may not terminate and relies on its transition budget. The Lean refinement of the guarded engine is not done.
- **That the Rust engine realizes the Lean semantics.** The refinement covers only the single-input matcher (`Tect/Refinement/RustEngine.lean`).
- **That the parser produces the Lean `Program`.**
- **Decidability or complexity of the checker.** Not yet stated (planned).
- **That Tect can model any architecture.** Expressiveness for real systems is assessed by case studies, not by a universality theorem; see `SUGGESTIONS.md` on the `suggestions` branch.

## Cost of adding absence guards

Absence guards (inhibitor arcs) are what make the model universal, and they are now part of the language. As a consequence reachability-style questions about a program are undecidable in general (the two-counter compilation above is exactly such a reduction), and exact answers to them, including exact cost, cannot be promised. Tect treats universality as a side effect to be bounded (budgets, and clearly labelled incomplete results), not as a goal.
