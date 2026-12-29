# Computational universality via guarded transitions

This track studies a hypothetical extension of Tect. Tect itself is not
claimed to be Turing complete (see [../CLAIMS.md](../CLAIMS.md)). Absence
guards are also what would make reachability-style questions about a program
undecidable, so the extension is a measure of the boundary, not a roadmap item.

## Objective

This development investigates the smallest semantic extension that makes
Tect capable of faithfully simulating a universal machine. The first target
is a finite two-counter Minsky machine. Its two counters are represented by
the multiplicities of two artifact IDs; its finite instruction labels are
represented by control locations.

The development is constructive. The earlier lambda-calculus feasibility
results record what the existing, unextended semantics cannot directly
express; this track gives a positive universality theorem for an explicitly
extended semantics, to show where that boundary lies.

## Minimal semantic extension

GuardedTransitions.lean adds a generic finite transition model over
unbounded artifact multiplicities.

A transition consists of:

- a source control location and target control location;
- zero or more artifact guards;
- a multiset of artifacts to consume;
- a multiset of artifacts to produce.

The available guards are:

- absent(a): the current multiplicity of artifact a is zero;
- present(a): the current multiplicity of artifact a is positive.

Every guard and every input-resource requirement is checked against the same
pre-transition marking. If all checks pass, the consume and produce effects
are applied atomically. This is a guarded multiset transition system with
inhibitor (absence) tests.

The formal model deliberately separates guard evaluation from effects. A
guard is observational: it does not consume an occurrence. A positive
decrement uses a present guard and separately consumes one occurrence. A
zero branch uses an absent guard and has no counter effect.

## Counter-machine encoding

CounterMachineCompilation.lean defines a finite machine as a list of
labelled instructions with unique labels. Missing labels halt. This finite
representation matters: an arbitrary Lean function Nat → Instruction
would not, by itself, constitute an effective finite program description.

The encoding assigns the two counter artifacts distinct IDs:

- artifact 0 represents the left counter;
- artifact 1 represents the right counter.

Instructions compile as follows:

| Machine instruction | Guarded transition |
|---|---|
| halt | No outgoing transition |
| increment c target | Produce one occurrence of artifact c; jump to target |
| decrementOrJump c zero positive — zero case | Require absent(c); preserve the marking; jump to zero |
| decrementOrJump c zero positive — positive case | Require present(c); consume one c; jump to positive |

encodeFiniteCounterMachine compiles the entire finite instruction table into
a finite static transition list. Unique control labels prevent instruction
definitions from introducing competing transitions at the same program
counter. The zero and positive guards are mutually exclusive and exhaustive,
so a conditional decrement selects exactly one branch.

## Checked results

The Lean modules currently prove:

1. zero_and_positive_guards_are_exclusive: zero and positive guards cannot
   both hold.
2. zero_or_positive_guard_holds: exactly one of the two guards holds for
   every natural-number marking.
3. conditional_decrement_branch_choice: the zero-preserving and
   positive-decrement transitions select the intended branch.
4. encodeCounterInstruction_step_correct: compiling one instruction
   preserves its exact one-step behavior.
5. encodeFiniteCode_step_correct: compiling a finite instruction table
   preserves the complete one-step successor set. This is a two-way result:
   the compiled architecture has exactly the source machine's successor,
   not merely at least one correct successor.
6. finiteCounterMachine_step_correct: the one-step correspondence for the
   finite machine interface.
7. runGuardedArchitectureFuel_correct: for every finite fuel bound, the
   compiled architecture preserves the machine's result, distinguishing
   halting from fuel exhaustion. The guarded runner also has an explicit
   branching outcome, and the theorem rules that outcome out for compiled
   machines.

These results establish a faithful finite-execution simulation of the
two-counter model by the guarded-transition semantics.

## Computational-universality consequence

Two-counter Minsky machines with finite labelled instruction tables and
zero-test/decrement instructions are a standard Turing-complete model. The
external computability theorem is not re-proved in this Lean development.
The present mechanized result establishes the remaining Tect-specific bridge:
each such finite machine can be compiled into a finite guarded architecture,
with exact one-step and finite-fuel correspondence.

Consequently, the guarded-transition extension is Turing complete, subject
to implementing the formal transition semantics in Tect's concrete parser
and runtime. This does not yet show that the current Rust engine or current
Tect source syntax supports these constructs.

Useful references for the standard two-counter result:

- Minsky, Computation: Finite and Infinite Machines (1967).
- TU Braunschweig, Games with Perfect Information, Theorem 10.10 and
  Remark 10.11: [lecture notes, section on counter machines](https://www.tu-braunschweig.de/fileadmin/Redaktionsgruppen/Institute_Fakultaet_1/TCS/Lecture_Notes/games.pdf#page=136).
- Mennicke, Towards Undecidability (CONCUR 2025), Definition 29 and
  Theorem 30: [paper](https://iccl.inf.tu-dresden.de/w/images/f/f8/CONCUR2025-06-ptime.pdf).

## Proposed source-level construct

The formal semantics suggests a compact guarded branch construct. The
following is illustrative syntax, not yet accepted by the Tect parser:

    fn decrement_or_jump(counter, zero_target, positive_target):
        branch when absent(counter):
            next zero_target

        branch when present(counter):
            consume counter
            next positive_target

The important contract is atomicity: all guards are evaluated on the same
pre-state, exactly one eligible branch is selected, and only that branch's
effects are committed.

A production syntax should avoid introducing redundant control-flow
constructs. It should reuse Tect's existing artifact declarations, function
labels, continuation targets, and token multiplicities.

## Remaining implementation work

The proof currently covers the formal extension, not the concrete Rust
implementation. The next steps are:

1. Specify guarded branches in the language grammar and semantic model.
2. Implement guard evaluation against one immutable pre-transition snapshot.
3. Apply selected branch consumption/production effects atomically.
4. Ensure the concrete runtime preserves unique occurrence identities and
   agrees with the formal count semantics.
5. Add parser, analyzer, engine, and serialization tests for zero, positive,
   competing guards, repeated artifact requirements, and branch effects.
6. Prove or test a refinement relation between the Rust runtime and the
   guarded Lean semantics.
7. Connect a standard finite Turing-machine model to the two-counter model,
   either with an additional checked compiler or a precisely cited external
   theorem plus a formal interface stating its assumptions.

Until the Rust implementation and its refinement are complete, the correct
claim is: the proposed guarded-transition semantics is sufficient for
Turing-complete computation; concrete Tect support is still to be implemented.
