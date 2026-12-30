import Tect.Semantics.Expansion

namespace Tect.Refinement.Combine

open Tect.Semantics

/-!
# Refinement of `server/src/combine.rs`

`Expr` mirrors `ExpansionExpr`: leaves are flat input positions, `product`
(`*`) takes every combination of its operands, `zip` (`~`) pairs them by
position. `combinations` is the specification: the list of member tuples an
expression denotes, as `(input position, member position)` pairs, the last
operand of a product varying fastest. `count` and `at` mirror the Rust
functions and are proved to agree with it. Overflow of `usize` is not modelled.
-/

/-- A combination of a function's inputs (`ExpansionExpr`). -/
inductive Expr where
  | input (position : Nat)
  | product (operands : List Expr)
  | zip (operands : List Expr)

/-- The size of each input's collection. -/
abbrev Sizes := Nat → Nat

mutual
/-- Specification: every member tuple an expression denotes, in order. -/
def combinations (size : Sizes) : Expr → List (List (Nat × Nat))
  | .input position =>
      (List.range (size position)).map fun member => [(position, member)]
  | .product operands => productCombinations size operands
  | .zip operands => zipCombinations size operands

/-- Product: the first operand varies slowest, the last fastest. -/
def productCombinations (size : Sizes) : List Expr → List (List (Nat × Nat))
  | [] => [[]]
  | operand :: rest =>
      (combinations size operand).flatMap fun first =>
        (productCombinations size rest).map fun second => first ++ second

/-- Zip: the same position in every operand. -/
def zipCombinations (size : Sizes) : List Expr → List (List (Nat × Nat))
  | [] => [[]]
  | [operand] => combinations size operand
  | operand :: rest =>
      List.zipWith (· ++ ·) (combinations size operand)
        (zipCombinations size rest)
end

mutual
/-- `Expr::count`: the number of applications, `none` on a size mismatch. -/
def count (size : Sizes) : Expr → Option Nat
  | .input position => some (size position)
  | .product operands => (counts size operands).map cartesianExpansionCount
  | .zip operands =>
      match counts size operands with
      | none => none
      | some [] => some 1
      | some (first :: rest) =>
          if rest.all (· == first) then some first else none

/-- The counts of all operands, `none` if any operand mismatches. -/
def counts (size : Sizes) : List Expr → Option (List Nat)
  | [] => some []
  | operand :: rest =>
      match count size operand, counts size rest with
      | some first, some others => some (first :: others)
      | _, _ => none
end

/-- Unfolding `counts` on a nonempty list. -/
theorem counts_cons (size : Sizes) (operand : Expr) (rest : List Expr)
    (all : List Nat) :
    counts size (operand :: rest) = some all ↔
      ∃ first others, count size operand = some first ∧
        counts size rest = some others ∧ all = first :: others := by
  rw [counts]
  cases hf : count size operand <;> cases hr : counts size rest <;> (simp; try exact eq_comm)

mutual
/-- The enumerated combinations are as many as `count` says. -/
theorem length_combinations (size : Sizes) :
    ∀ (expression : Expr) {total : Nat},
      count size expression = some total →
        (combinations size expression).length = total
  | .input position, total, counted => by
      simp only [count, Option.some.injEq] at counted
      simp [combinations, counted]
  | .product operands, total, counted => by
      unfold count at counted
      cases h : counts size operands with
      | none => simp [h] at counted
      | some all =>
          simp only [h, Option.map_some', Option.some.injEq] at counted
          subst counted
          exact length_productCombinations size operands h
  | .zip operands, total, counted => by
      unfold count at counted
      cases h : counts size operands with
      | none => simp [h] at counted
      | some all =>
          cases all with
          | nil =>
              cases operands with
              | nil =>
                  simp only [h] at counted
                  simp only [Option.some.injEq] at counted
                  subst counted
                  rfl
              | cons operand rest =>
                  obtain ⟨_, _, _, _, impossible⟩ :=
                    (counts_cons size operand rest []).mp h
                  cases impossible
          | cons first rest =>
              simp only [h] at counted
              split at counted
              · rename_i allEqual
                simp only [Option.some.injEq] at counted
                subst counted
                exact length_zipCombinations size operands h (by
                  intro c member
                  have := List.all_eq_true.mp allEqual c member
                  simpa using this)
              · simp at counted

theorem length_productCombinations (size : Sizes) :
    ∀ (operands : List Expr) {all : List Nat},
      counts size operands = some all →
        (productCombinations size operands).length =
          cartesianExpansionCount all
  | [], all, countsEq => by
      simp only [counts, Option.some.injEq] at countsEq
      subst countsEq
      rfl
  | operand :: rest, all, countsEq => by
      obtain ⟨first, others, firstEq, othersEq, rfl⟩ :=
        (counts_cons size operand rest all).mp countsEq
      have head := length_combinations size operand firstEq
      have tail := length_productCombinations size rest othersEq
      simp only [productCombinations, List.length_flatMap, List.length_map,
        tail, cartesianExpansionCount]
      rw [sum_map_const, head]

theorem length_zipCombinations (size : Sizes) :
    ∀ (operands : List Expr) {first : Nat} {rest : List Nat},
      counts size operands = some (first :: rest) →
      (∀ c ∈ rest, c = first) →
        (zipCombinations size operands).length = first
  | [], first, rest, countsEq, _ => by
      simp [counts] at countsEq
  | [operand], first, rest, countsEq, _ => by
      obtain ⟨a, others, aEq, othersEq, shape⟩ :=
        (counts_cons size operand [] (first :: rest)).mp countsEq
      simp only [counts, Option.some.injEq] at othersEq
      subst othersEq
      simp only [List.cons.injEq] at shape
      obtain ⟨rfl, _⟩ := shape
      exact length_combinations size operand aEq
  | operand :: next :: more, first, rest, countsEq, equal => by
      obtain ⟨a, others, aEq, othersEq, shape⟩ :=
        (counts_cons size operand (next :: more) (first :: rest)).mp countsEq
      simp only [List.cons.injEq] at shape
      obtain ⟨rfl, rfl⟩ := shape
      cases rest with
      | nil =>
          obtain ⟨_, _, _, _, impossible⟩ :=
            (counts_cons size next more []).mp othersEq
          cases impossible
      | cons second tail =>
          have secondEq : second = first := equal second (by simp)
          have tailEqual : ∀ c ∈ tail, c = second := by
            intro c member
            rw [secondEq]
            exact equal c (by simp [member])
          have head := length_combinations size operand aEq
          have remaining :=
            length_zipCombinations size (next :: more) othersEq tailEqual
          simp only [zipCombinations, List.length_zipWith, head, remaining,
            secondEq, Nat.min_self]
end


/-- Mixed-radix digits, least significant first (the Rust loop over reversed counts). -/
def digitsRev : List Nat → Nat → List Nat
  | [], _ => []
  | count :: counts, remainder =>
      (remainder % count) :: digitsRev counts (remainder / count)

/-- The member position of each operand for one application, as `Expr::at` computes. -/
def decode (counts : List Nat) (index : Nat) : List Nat :=
  (digitsRev counts.reverse index).reverse

theorem count_append (xs ys : List Nat) :
    cartesianExpansionCount (xs ++ ys) =
      cartesianExpansionCount xs * cartesianExpansionCount ys := by
  induction xs with
  | nil => simp [cartesianExpansionCount]
  | cons x xs h => simp [cartesianExpansionCount, h, Nat.mul_assoc]

theorem count_reverse (xs : List Nat) :
    cartesianExpansionCount xs.reverse = cartesianExpansionCount xs := by
  induction xs with
  | nil => rfl
  | cons x xs h =>
      simp [List.reverse_cons, count_append, h, cartesianExpansionCount,
        Nat.mul_comm]

theorem digitsRev_append_single (xs : List Nat) (c r : Nat) :
    digitsRev (xs ++ [c]) r =
      digitsRev xs r ++ [(r / cartesianExpansionCount xs) % c] := by
  induction xs generalizing r with
  | nil => simp [digitsRev, cartesianExpansionCount]
  | cons x xs h =>
      simp only [List.cons_append, digitsRev, h, cartesianExpansionCount,
        Nat.div_div_eq_div_mul]

theorem digitsRev_mod (xs : List Nat) (r : Nat) :
    digitsRev xs (r % cartesianExpansionCount xs) = digitsRev xs r := by
  induction xs generalizing r with
  | nil => simp [digitsRev]
  | cons x xs h =>
      simp only [digitsRev, cartesianExpansionCount]
      rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _),
        Nat.mod_mul_right_div_self, h]

/-- Peel the most significant digit off the front. -/
theorem decode_cons (c : Nat) (cs : List Nat) (index : Nat) :
    decode (c :: cs) index =
      ((index / cartesianExpansionCount cs) % c) ::
        decode cs (index % cartesianExpansionCount cs) := by
  unfold decode
  rw [List.reverse_cons, digitsRev_append_single, List.reverse_append,
    count_reverse, ← digitsRev_mod, count_reverse]
  simp

/-- `Expr::at` uses `max 1` so a size-0 operand cannot divide by zero. -/
def operandCount (size : Sizes) (operand : Expr) : Nat :=
  max ((count size operand).getD 0) 1

mutual
/-- `Expr::at`: the members that application number `index` is applied to. -/
def memberAt (size : Sizes) : Expr → Nat → List (Nat × Nat)
  | .input position, index => [(position, index)]
  | .zip operands, index => memberAtZip size operands index
  | .product operands, index =>
      memberAtWith size operands (decode (operands.map (operandCount size)) index)

/-- Every operand of a zip at the same position. -/
def memberAtZip (size : Sizes) : List Expr → Nat → List (Nat × Nat)
  | [], _ => []
  | operand :: rest, index =>
      memberAt size operand index ++ memberAtZip size rest index

/-- Each operand of a product at its own decoded position. -/
def memberAtWith (size : Sizes) : List Expr → List Nat → List (Nat × Nat)
  | operand :: rest, position :: positions =>
      memberAt size operand position ++ memberAtWith size rest positions
  | _, _ => []
end

/-- Indexing a nested enumeration with fixed inner length is mixed-radix. -/
theorem getElem?_flatMap_map {α : Type} (outer inner : List (List α))
    (width : Nat) (innerLength : inner.length = width)
    (a b : Nat) (aLt : a < outer.length) (bLt : b < width) :
    (outer.flatMap fun first => inner.map fun second => first ++ second)[a * width + b]? =
      some (outer[a] ++ inner[b]'(innerLength ▸ bLt)) := by
  induction outer generalizing a with
  | nil => simp at aLt
  | cons head tail h =>
      simp only [List.flatMap_cons]
      cases a with
      | zero =>
          rw [Nat.zero_mul, Nat.zero_add,
            List.getElem?_append_left (by simp [innerLength, bLt])]
          simp [bLt, innerLength]
      | succ a =>
          have shifted : (a + 1) * width + b = (inner.map fun second => head ++ second).length +
              (a * width + b) := by
            simp [innerLength, Nat.succ_mul]
            omega
          rw [shifted, List.getElem?_append_right (by omega)]
          simp only [List.length_map, innerLength, Nat.add_sub_cancel_left]
          simpa using h a (by simpa using aLt)

/-- The same, stated through the elements found at each index. -/
theorem getElem?_flatMap_map_some {α : Type} (outer inner : List (List α))
    (width : Nat) (innerLength : inner.length = width)
    (a b : Nat) (x y : List α) (outerAt : outer[a]? = some x)
    (innerAt : inner[b]? = some y) (bLt : b < width) :
    (outer.flatMap fun first => inner.map fun second => first ++ second)[a * width + b]? =
      some (x ++ y) := by
  have aLt : a < outer.length := (List.getElem?_eq_some_iff.mp outerAt).1
  rw [getElem?_flatMap_map outer inner width innerLength a b aLt bLt]
  have xEq : outer[a] = x := by
    have := List.getElem?_eq_getElem aLt
    rw [this] at outerAt
    exact Option.some.inj outerAt
  have yEq : inner[b]'(innerLength ▸ bLt) = y := by
    have := List.getElem?_eq_getElem (innerLength ▸ bLt : b < inner.length)
    rw [this] at innerAt
    exact Option.some.inj innerAt
  rw [xEq, yEq]

theorem count_cons_pos {a : Nat} {rest : List Nat}
    (positive : 0 < cartesianExpansionCount (a :: rest)) :
    0 < a ∧ 0 < cartesianExpansionCount rest := by
  simpa [cartesianExpansionCount, Nat.pos_iff_ne_zero, Nat.mul_ne_zero_iff] using positive

/-- With every operand non-empty, `max 1` changes nothing. -/
theorem operandCounts_eq (size : Sizes) :
    ∀ (operands : List Expr) {all : List Nat},
      counts size operands = some all →
      0 < cartesianExpansionCount all →
        operands.map (operandCount size) = all
  | [], all, countsEq, _ => by
      simp only [counts, Option.some.injEq] at countsEq
      subst countsEq
      rfl
  | operand :: rest, all, countsEq, positive => by
      obtain ⟨first, others, firstEq, othersEq, rfl⟩ :=
        (counts_cons size operand rest all).mp countsEq
      obtain ⟨firstPos, othersPos⟩ := count_cons_pos positive
      have tail := operandCounts_eq size rest othersEq othersPos
      simp only [List.map_cons, tail, operandCount, firstEq, Option.getD_some,
        List.cons.injEq, and_true]
      omega

mutual
/-- `Expr::at` enumerates exactly the specified combinations, in order. -/
theorem memberAt_correct (size : Sizes) :
    ∀ (expression : Expr) {total : Nat},
      count size expression = some total →
      ∀ index, index < total →
        (combinations size expression)[index]? = some (memberAt size expression index)
  | .input position, total, counted, index, below => by
      simp only [count, Option.some.injEq] at counted
      subst counted
      simp [combinations, memberAt, below]
  | .product operands, total, counted, index, below => by
      unfold count at counted
      cases h : counts size operands with
      | none => simp [h] at counted
      | some all =>
          simp only [h, Option.map_some', Option.some.injEq] at counted
          subst counted
          have positive : 0 < cartesianExpansionCount all := by omega
          simp only [combinations, memberAt]
          rw [operandCounts_eq size operands h positive]
          exact memberAtWith_correct size operands h index below
  | .zip operands, total, counted, index, below => by
      unfold count at counted
      cases h : counts size operands with
      | none => simp [h] at counted
      | some all =>
          cases all with
          | nil =>
              cases operands with
              | nil =>
                  simp only [h, Option.some.injEq] at counted
                  subst counted
                  have indexZero : index = 0 := by omega
                  subst indexZero
                  simp [combinations, zipCombinations, memberAt, memberAtZip]
              | cons operand rest =>
                  obtain ⟨_, _, _, _, impossible⟩ :=
                    (counts_cons size operand rest []).mp h
                  cases impossible
          | cons first rest =>
              simp only [h] at counted
              split at counted
              · rename_i allEqual
                simp only [Option.some.injEq] at counted
                subst counted
                exact memberAtZip_correct size operands h (by
                  intro c member
                  have := List.all_eq_true.mp allEqual c member
                  simpa using this) index below
              · simp at counted

theorem memberAtWith_correct (size : Sizes) :
    ∀ (operands : List Expr) {all : List Nat},
      counts size operands = some all →
      ∀ index, index < cartesianExpansionCount all →
        (productCombinations size operands)[index]? =
          some (memberAtWith size operands (decode all index))
  | [], all, countsEq, index, below => by
      simp only [counts, Option.some.injEq] at countsEq
      subst countsEq
      have indexZero : index = 0 := by
        simp [cartesianExpansionCount] at below
        omega
      subst indexZero
      simp [productCombinations, memberAtWith, decode, digitsRev]
  | operand :: rest, all, countsEq, index, below => by
      obtain ⟨first, others, firstEq, othersEq, rfl⟩ :=
        (counts_cons size operand rest all).mp countsEq
      have positive : 0 < cartesianExpansionCount (first :: others) := by omega
      obtain ⟨firstPos, othersPos⟩ := count_cons_pos positive
      simp only [cartesianExpansionCount] at below
      have quotientLt : index / (cartesianExpansionCount others) < first :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact below)
      have remainderLt : index % (cartesianExpansionCount others) < (cartesianExpansionCount others) := Nat.mod_lt _ othersPos
      have digit : (index / (cartesianExpansionCount others)) % first = index / (cartesianExpansionCount others) :=
        Nat.mod_eq_of_lt quotientLt
      have outerAt :=
        memberAt_correct size operand firstEq (index / (cartesianExpansionCount others)) quotientLt
      have innerAt :=
        memberAtWith_correct size rest othersEq (index % (cartesianExpansionCount others)) remainderLt
      have innerLength := length_productCombinations size rest othersEq
      have combined :=
        getElem?_flatMap_map_some (combinations size operand)
          (productCombinations size rest) (cartesianExpansionCount others) innerLength (index / (cartesianExpansionCount others))
          (index % (cartesianExpansionCount others)) _ _ outerAt innerAt remainderLt
      have recompose :
          index / cartesianExpansionCount others * cartesianExpansionCount others +
            index % cartesianExpansionCount others = index := by
        have := Nat.div_add_mod index (cartesianExpansionCount others)
        rwa [Nat.mul_comm] at this
      rw [recompose] at combined
      simp only [productCombinations]
      rw [combined]
      simp [decode_cons, digit, memberAtWith]

theorem memberAtZip_correct (size : Sizes) :
    ∀ (operands : List Expr) {first : Nat} {rest : List Nat},
      counts size operands = some (first :: rest) →
      (∀ c ∈ rest, c = first) →
      ∀ index, index < first →
        (zipCombinations size operands)[index]? =
          some (memberAtZip size operands index)
  | [], first, rest, countsEq, _, index, below => by
      simp [counts] at countsEq
  | [operand], first, rest, countsEq, _, index, below => by
      obtain ⟨a, others, aEq, othersEq, shape⟩ :=
        (counts_cons size operand [] (first :: rest)).mp countsEq
      simp only [counts, Option.some.injEq] at othersEq
      subst othersEq
      simp only [List.cons.injEq] at shape
      obtain ⟨rfl, _⟩ := shape
      simpa [zipCombinations, memberAtZip] using
        memberAt_correct size operand aEq index below
  | operand :: next :: more, first, rest, countsEq, equal, index, below => by
      obtain ⟨a, others, aEq, othersEq, shape⟩ :=
        (counts_cons size operand (next :: more) (first :: rest)).mp countsEq
      simp only [List.cons.injEq] at shape
      obtain ⟨rfl, rfl⟩ := shape
      cases rest with
      | nil =>
          obtain ⟨_, _, _, _, impossible⟩ :=
            (counts_cons size next more []).mp othersEq
          cases impossible
      | cons second tail =>
          have secondEq : second = first := equal second (by simp)
          have tailEqual : ∀ c ∈ tail, c = second := by
            intro c member
            rw [secondEq]
            exact equal c (by simp [member])
          have outerAt := memberAt_correct size operand aEq index below
          have innerAt :=
            memberAtZip_correct size (next :: more) othersEq tailEqual index
              (by omega)
          simp only [zipCombinations, List.getElem?_zipWith, outerAt, innerAt,
            memberAtZip]
end

mutual
/-- `Expr::inputs`: the input positions, left to right. -/
def inputs : Expr → List Nat
  | .input position => [position]
  | .product operands => inputsOfAll operands
  | .zip operands => inputsOfAll operands

def inputsOfAll : List Expr → List Nat
  | [] => []
  | operand :: rest => inputs operand ++ inputsOfAll rest
end

/-- The inputs of an optional expression. -/
def inputsOf : Option Expr → List Nat
  | none => []
  | some expression => inputs expression

/-- `ExpansionExpr::rebuild`: no operand disappears, one collapses, more stay. -/
def rebuild (make : List Expr → Expr) : List Expr → Option Expr
  | [] => none
  | [only] => some only
  | kept => some (make kept)

mutual
/-- `ExpansionExpr::prune`: keep only the inputs that expand. -/
def prune (keep : Nat → Bool) : Expr → Option Expr
  | .input position => if keep position then some (.input position) else none
  | .product operands => rebuild .product (pruneAll keep operands)
  | .zip operands => rebuild .zip (pruneAll keep operands)

def pruneAll (keep : Nat → Bool) : List Expr → List Expr
  | [] => []
  | operand :: rest =>
      match prune keep operand with
      | none => pruneAll keep rest
      | some kept => kept :: pruneAll keep rest
end

theorem inputsOf_rebuild (make : List Expr → Expr)
    (made : ∀ operands, inputs (make operands) = inputsOfAll operands)
    (kept : List Expr) :
    inputsOf (rebuild make kept) = inputsOfAll kept := by
  match kept with
  | [] => rfl
  | [only] => simp [rebuild, inputsOf, inputsOfAll]
  | first :: second :: more => simp [rebuild, inputsOf, made]

mutual
/-- Pruning loses no expanding input, adds none and keeps their order. -/
theorem inputs_prune (keep : Nat → Bool) :
    ∀ expression : Expr,
      inputsOf (prune keep expression) = (inputs expression).filter keep
  | .input position => by
      by_cases kept : keep position <;> simp [prune, inputsOf, inputs, kept]
  | .product operands => by
      simp only [prune, inputs]
      rw [inputsOf_rebuild .product (fun _ => rfl), inputsOfAll_prune keep operands]
  | .zip operands => by
      simp only [prune, inputs]
      rw [inputsOf_rebuild .zip (fun _ => rfl), inputsOfAll_prune keep operands]

theorem inputsOfAll_prune (keep : Nat → Bool) :
    ∀ operands : List Expr,
      inputsOfAll (pruneAll keep operands) = (inputsOfAll operands).filter keep
  | [] => rfl
  | operand :: rest => by
      have head := inputs_prune keep operand
      have tail := inputsOfAll_prune keep rest
      simp only [pruneAll, inputsOfAll, List.filter_append]
      cases pruned : prune keep operand with
      | none =>
          simp only [pruned, inputsOf] at head
          simp [head, tail]
      | some kept =>
          simp only [pruned, inputsOf] at head
          simp [inputsOfAll, head, tail]
end

mutual
/-- `ExpansionExpr::symbolic`, evaluated at concrete sizes: a zip takes its
first operand's size. -/
def symbolic (size : Nat → Option Nat) : Expr → Option Nat
  | .input position => size position
  | .product operands => symbolicProduct size operands
  | .zip [] => none
  | .zip (operand :: _) => symbolic size operand

def symbolicProduct (size : Nat → Option Nat) : List Expr → Option Nat
  | [] => some 1
  | operand :: rest =>
      match symbolic size operand, symbolicProduct size rest with
      | some first, some others => some (first * others)
      | _, _ => none
end

mutual
/-- A zip with no operand has no first size to follow. -/
def zipsNonempty : Expr → Bool
  | .input _ => true
  | .product operands => allZipsNonempty operands
  | .zip [] => false
  | .zip operands => allZipsNonempty operands

def allZipsNonempty : List Expr → Bool
  | [] => true
  | operand :: rest => zipsNonempty operand && allZipsNonempty rest
end

mutual
/-- The symbolic count evaluates to the numeric count. -/
theorem symbolic_eq_count (size : Sizes) :
    ∀ (expression : Expr), zipsNonempty expression = true →
      ∀ {total : Nat}, count size expression = some total →
        symbolic (fun position => some (size position)) expression = some total
  | .input position, _, total, counted => by
      simp only [count, Option.some.injEq] at counted
      simp [symbolic, counted]
  | .product operands, nonempty, total, counted => by
      unfold count at counted
      cases h : counts size operands with
      | none => simp [h] at counted
      | some all =>
          simp only [h, Option.map_some', Option.some.injEq] at counted
          subst counted
          exact symbolicProduct_eq_count size operands (by simpa [zipsNonempty] using nonempty) h
  | .zip operands, nonempty, total, counted => by
      cases operands with
      | nil => simp [zipsNonempty] at nonempty
      | cons operand rest =>
          unfold count at counted
          cases h : counts size (operand :: rest) with
          | none => simp [h] at counted
          | some all =>
              obtain ⟨first, others, firstEq, _, rfl⟩ :=
                (counts_cons size operand rest all).mp h
              simp only [h] at counted
              split at counted
              · simp only [Option.some.injEq] at counted
                subst counted
                have head := symbolic_eq_count size operand
                  (by
                    have := nonempty
                    simp only [zipsNonempty, allZipsNonempty,
                      Bool.and_eq_true] at this
                    exact this.1) firstEq
                simpa [symbolic] using head
              · simp at counted

theorem symbolicProduct_eq_count (size : Sizes) :
    ∀ (operands : List Expr), allZipsNonempty operands = true →
      ∀ {all : List Nat}, counts size operands = some all →
        symbolicProduct (fun position => some (size position)) operands =
          some (cartesianExpansionCount all)
  | [], _, all, countsEq => by
      simp only [counts, Option.some.injEq] at countsEq
      subst countsEq
      rfl
  | operand :: rest, nonempty, all, countsEq => by
      obtain ⟨first, others, firstEq, othersEq, rfl⟩ :=
        (counts_cons size operand rest all).mp countsEq
      simp only [allZipsNonempty, Bool.and_eq_true] at nonempty
      have head := symbolic_eq_count size operand nonempty.1 firstEq
      have tail := symbolicProduct_eq_count size rest nonempty.2 othersEq
      simp [symbolicProduct, head, tail, cartesianExpansionCount]
end

/-- `normalize`: the top-level items combine as a product; inputs that do not
expand are left out. -/
def normalize (keep : Nat → Bool) (items : List Expr) : Option Expr :=
  prune keep (.product items)

/-! ## Vectors mirrored from `server/src/combine.rs` tests

Each example has the numbers of the Rust test of the same name. -/

namespace Vectors

open Expr

/-- Sizes given as a list indexed by input position. -/
def sizes (values : List Nat) : Sizes := fun position => values.getD position 0

example : count (sizes [3, 4]) (.product [.input 0, .input 1]) = some 12 := by decide
example : count (sizes [4, 4]) (.zip [.input 0, .input 1]) = some 4 := by decide
example : count (sizes [3, 4]) (.zip [.input 0, .input 1]) = none := by decide
example : count (sizes [0, 0]) (.zip [.input 0, .input 1]) = some 0 := by decide
example : count (sizes [0, 5]) (.product [.input 0, .input 1]) = some 0 := by decide

/-- `(0 ~ 1) * 2` -/
def grouped : Expr := .product [.zip [.input 0, .input 1], .input 2]

example : count (sizes [3, 3, 4]) grouped = some 12 := by decide
example : count (sizes [3, 4, 4]) grouped = none := by decide

/-- The last operand of a product varies fastest. -/
example :
    (combinations (sizes [2, 3]) (.product [.input 0, .input 1])).map
        (fun tuple => tuple.map Prod.snd) =
      [[0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2]] := by decide

/-- A zip uses the same position in every operand. -/
example :
    (combinations (sizes [3, 3]) (.zip [.input 0, .input 1]))[2]? =
      some [(0, 2), (1, 2)] := by decide

/-- Nested groups enumerate every member once. -/
example : (combinations (sizes [2, 2, 3]) grouped).length = 6 := by decide
example :
    (combinations (sizes [2, 2, 3]) grouped)[4]? =
      some [(0, 1), (1, 1), (2, 1)] := by decide
example : memberAt (sizes [2, 2, 3]) grouped 4 = [(0, 1), (1, 1), (2, 1)] := by decide

/-- Inputs that do not expand are left out. -/
def items : List Expr := [.zip [.input 0, .input 1], .input 2, .input 3]

example : inputsOf (normalize (fun p => [0, 1, 3].contains p) items) = [0, 1, 3] := by decide
example : inputsOf (normalize (fun p => [2].contains p) items) = [2] := by decide
example : inputsOf (normalize (fun p => [1, 2].contains p) items) = [1, 2] := by decide
example : inputsOf (normalize (fun _ => false) items) = [] := by decide

end Vectors

end Tect.Refinement.Combine
