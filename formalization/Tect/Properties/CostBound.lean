namespace Tect.Properties

/-!
# Cost recursion bound

Abstract model of the cost analysis (`server/src/cost.rs`). Costs are values in
`Nat`: the evaluation of the symbolic polynomials at one fixed assignment of
collection sizes. Evaluation commutes with `+`, and the termwise maximum of two
polynomials evaluates to at least the pointwise maximum, so a bound that holds
for every `Nat` valuation here is sound for the symbolic one.

A static graph gives each function `f` its number of applications `apps f` and,
per output branch, the list of functions that follow that branch. Alternative
branches are alternatives (maximum); the functions that follow one branch all
run (sum).
-/

variable {F : Type}

/-- Cost recursion: own applications plus the worst branch, a branch costing
the sum of its successors. -/
def branchSum (cost : F → Nat) (successors : List F) : Nat :=
  (successors.map cost).sum

/-- The worst branch of a function. -/
def worstBranch (cost : F → Nat) (branches : List (List F)) : Nat :=
  (branches.map (branchSum cost)).foldr max 0

/-- The recursion computed by the analysis. -/
def CostRecursion (apps : F → Nat) (succ : F → List (List F))
    (cost : F → Nat) : Prop :=
  ∀ f, cost f = apps f + worstBranch cost (succ f)

mutual
/-- `Run f n`: one execution from `f` that applies functions `n` times in
total. Exactly one branch of `f` is taken and all its successors run. -/
inductive Run (apps : F → Nat) (succ : F → List (List F)) : F → Nat → Prop
  | step (f : F) (branch : List F) (n : Nat) :
      branch ∈ succ f → RunAll apps succ branch n →
      Run apps succ f (apps f + n)

/-- All the listed functions run, one execution each. -/
inductive RunAll (apps : F → Nat) (succ : F → List (List F)) :
    List F → Nat → Prop
  | nil : RunAll apps succ [] 0
  | cons (g : F) (gs : List F) (n m : Nat) :
      Run apps succ g n → RunAll apps succ gs m →
      RunAll apps succ (g :: gs) (n + m)
end

/-- Every branch is bounded by the worst branch. -/
theorem le_worstBranch (cost : F → Nat) (branches : List (List F))
    (branch : List F) (member : branch ∈ branches) :
    branchSum cost branch ≤ worstBranch cost branches := by
  induction branches with
  | nil => simp at member
  | cons head tail hypothesis =>
      simp only [worstBranch, List.map_cons, List.foldr_cons]
      rcases List.mem_cons.mp member with rfl | inTail
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (hypothesis inTail) (Nat.le_max_right _ _)

/-- Soundness: no execution costs more than the recursion says. -/
theorem run_le {apps : F → Nat} {succ : F → List (List F)} {cost : F → Nat}
    (recursion : CostRecursion apps succ cost) {f : F} {n : Nat}
    (run : Run apps succ f n) : n ≤ cost f :=
  Run.rec
    (motive_1 := fun f n _ => n ≤ cost f)
    (motive_2 := fun gs n _ => n ≤ (gs.map cost).sum)
    (fun f branch n member _ inner => by
      show apps f + n ≤ cost f
      have worst := le_worstBranch cost (succ f) branch member
      rw [recursion f]
      unfold branchSum at worst
      omega)
    (by simp)
    (fun g gs n m _ _ first rest => by
      show n + m ≤ ((g :: gs).map cost).sum
      simp only [List.map_cons, List.sum_cons]
      omega)
    run

/-- The program bound is the cost of the entry point: it bounds every run. -/
theorem entry_cost_bounds_every_run {apps : F → Nat}
    {succ : F → List (List F)} {cost : F → Nat}
    (recursion : CostRecursion apps succ cost) (entry : F) (total : Nat)
    (run : Run apps succ entry total) : total ≤ cost entry :=
  run_le recursion run

/-- Functions that follow one branch all run: the branch costs their sum, not
their maximum. -/
theorem same_branch_functions_add {apps : F → Nat}
    {succ : F → List (List F)} (f g h : F) (branch : List F)
    (member : branch ∈ succ f) (hasBoth : branch = [g, h])
    (gCost hCost : Nat) (gRun : Run apps succ g gCost)
    (hRun : Run apps succ h hCost) :
    Run apps succ f (apps f + (gCost + (hCost + 0))) := by
  subst hasBoth
  exact .step f [g, h] _ member
    (.cons g [h] gCost (hCost + 0) gRun
      (.cons h [] hCost 0 hRun .nil))

end Tect.Properties
