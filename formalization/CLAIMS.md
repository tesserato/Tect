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

- **Turing-completeness of Tect.** The current semantics has no zero-test (see the boundary results above), so it is not expected to be Turing complete. The universality track covers an extended semantics with absence guards that is not implemented in the parser or engine.
- **That the Rust engine realizes the Lean semantics.** The refinement covers only the single-input matcher (`Tect/Refinement/RustEngine.lean`).
- **That the parser produces the Lean `Program`.**
- **Decidability or complexity of the checker.** Not yet stated (planned).
- **That Tect can model any architecture.** Expressiveness for real systems is assessed by case studies, not by a universality theorem; see `SUGGESTIONS.md` on the `suggestions` branch.

## Cost of adding absence guards

Absence guards (inhibitor arcs) are what would make the model universal. They would also make reachability-style questions about a program undecidable in general (the two-counter compilation above is exactly such a reduction). Universality is therefore not pursued as a goal; the decidability statement is planned in `DECIDABILITY.md`.
