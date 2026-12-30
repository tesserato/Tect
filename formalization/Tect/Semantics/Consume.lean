namespace Tect.Semantics

/-!
# Consume-once and the conflict check

A variable or error occurrence is consumed by exactly one function. After an
output branch, the functions that follow it fire one after another on the
remaining occurrences (`server/src/engine.rs`: `consume`, `fire`). Constants are
never consumed and play no role here, so a kind is a non-constant artifact.

`Need` gives how many occurrences of each kind a function takes. `avail` gives
how many are in the pool.
-/

/-- Occurrences of each artifact kind that a function takes. -/
abbrev Need := Nat → Nat

/-- Fire the functions in order. A function stalls if the pool lacks the
occurrences it takes; otherwise it removes them. -/
def runSequence (kinds : List Nat) : (Nat → Nat) → List Need → Option (Nat → Nat)
  | avail, [] => some avail
  | avail, function :: rest =>
      if kinds.all (fun kind => decide (function kind ≤ avail kind)) then
        runSequence kinds (fun kind => avail kind - function kind) rest
      else
        none

/-- The conflict rule for one kind, over the occurrences each successive function
takes. `taken` is what the earlier functions took. A conflict is a function that
takes the kind after an earlier one did and finds too few left. -/
def conflictFreeFor (available : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | taken, need :: rest =>
      (0 < taken → 0 < need → taken + need ≤ available) ∧
        conflictFreeFor available (taken + need) rest

/-- Conflict-free for every kind. -/
def ConflictFree (kinds : List Nat) (avail : Nat → Nat)
    (functions : List Need) : Prop :=
  ∀ kind ∈ kinds, conflictFreeFor (avail kind) 0 (functions.map (· kind))

/-- Total demand for one kind. -/
def demand (kind : Nat) (functions : List Need) : Nat :=
  (functions.map (· kind)).foldr (· + ·) 0

/-- Each function's own demand is part of the total. -/
theorem le_demand (kind : Nat) :
    ∀ (functions : List Need) (function : Need),
      function ∈ functions → function kind ≤ demand kind functions
  | [], function, member => by simp at member
  | head :: tail, function, member => by
      simp only [demand, List.map_cons, List.foldr_cons]
      rcases List.mem_cons.mp member with rfl | inTail
      · omega
      · have := le_demand kind tail function inTail
        simp only [demand] at this
        omega

/-- Firing in order succeeds exactly when the total demand fits the pool. -/
theorem runSequence_isSome_iff (kinds : List Nat) :
    ∀ (functions : List Need) (avail : Nat → Nat),
      (runSequence kinds avail functions).isSome = true ↔
        ∀ kind ∈ kinds, demand kind functions ≤ avail kind
  | [], avail => by simp [runSequence, demand]
  | function :: rest, avail => by
      have step := runSequence_isSome_iff kinds rest
        (fun kind => avail kind - function kind)
      simp only [runSequence]
      split
      · rename_i fits
        rw [step]
        simp only [List.all_eq_true, decide_eq_true_eq] at fits
        constructor
        · intro h kind member
          have := h kind member
          have := fits kind member
          simp only [demand, List.map_cons, List.foldr_cons] at *
          omega
        · intro h kind member
          have := h kind member
          have := fits kind member
          simp only [demand, List.map_cons, List.foldr_cons] at *
          omega
      · rename_i notFits
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
        intro h
        apply notFits
        simp only [List.all_eq_true, decide_eq_true_eq]
        intro kind member
        have := h kind member
        simp only [demand, List.map_cons, List.foldr_cons] at this
        omega

/-- One kind, in numbers: the rule is exactly "everything fits". -/
theorem conflictFreeFor_iff (available : Nat) :
    ∀ (needs : List Nat) (taken : Nat), taken ≤ available →
      ((∀ need ∈ needs, need ≤ available) ∧ conflictFreeFor available taken needs ↔
        taken + needs.foldr (· + ·) 0 ≤ available)
  | [], taken, below => by simp [conflictFreeFor, below]
  | need :: rest, taken, below => by
      simp only [List.mem_cons, forall_eq_or_imp, conflictFreeFor,
        List.foldr_cons]
      constructor
      · rintro ⟨⟨needFits, restFits⟩, noClash, tail⟩
        have clash : taken + need ≤ available := by
          rcases Nat.eq_zero_or_pos taken with rfl | takenPos
          · omega
          · rcases Nat.eq_zero_or_pos need with rfl | needPos
            · omega
            · exact noClash takenPos needPos
        have := (conflictFreeFor_iff available rest (taken + need) clash).mp
          ⟨restFits, tail⟩
        omega
      · intro total
        have clash : taken + need ≤ available := by omega
        have := (conflictFreeFor_iff available rest (taken + need) clash).mpr
          (by omega)
        refine ⟨⟨by omega, this.1⟩, fun _ _ => clash, this.2⟩

/-- **Soundness and completeness of the conflict check.** Firing the successors
of a branch one after another stalls exactly when some function alone needs more
than the pool holds (reported as `blocked`) or the check reports a conflict. -/
theorem runSequence_succeeds_iff_conflict_free (kinds : List Nat)
    (avail : Nat → Nat) (functions : List Need) :
    (runSequence kinds avail functions).isSome = true ↔
      (∀ function ∈ functions, ∀ kind ∈ kinds, function kind ≤ avail kind) ∧
        ConflictFree kinds avail functions := by
  rw [runSequence_isSome_iff]
  constructor
  · intro fits
    refine ⟨fun function member kind kindMember => ?_, fun kind kindMember => ?_⟩
    · have := fits kind kindMember
      have := le_demand kind functions function member
      omega
    · have := fits kind kindMember
      exact ((conflictFreeFor_iff (avail kind) _ 0 (Nat.zero_le _)).mpr
        (by simpa [demand] using this)).2
  · rintro ⟨solo, free⟩ kind member
    have each : ∀ need ∈ functions.map (· kind), need ≤ avail kind := by
      intro need inList
      obtain ⟨function, inFunctions, rfl⟩ := List.mem_map.mp inList
      exact solo function inFunctions kind member
    have := (conflictFreeFor_iff (avail kind) _ 0 (Nat.zero_le _)).mp
      ⟨each, free kind member⟩
    simpa [demand] using this

/-- Three consumers of two occurrences clash although every pair fits: a
pairwise check cannot be complete. -/
theorem pairwise_checking_is_incomplete :
    let needs : List Need := [fun _ => 1, fun _ => 1, fun _ => 1]
    (∀ first ∈ needs, ∀ second ∈ needs,
        first 0 + second 0 ≤ 2) ∧
      ¬ ((runSequence [0] (fun _ => 2) needs).isSome = true) := by
  decide

end Tect.Semantics
