import Tect.Semantics.Expansion

namespace Tect.Semantics

/-!
# Expansion counts with `*` and `~`

Model of the input expressions of a function (`server/src/combine.rs`): a
collection input contributes its members, `*` takes every combination of its
operands, `~` pairs the operands member by member. A combination is the list of
member indices chosen for each collection, in order. The number of
combinations is the number of logical invocations, which is what the cost
analysis multiplies by.
-/

/-- An input expression over collections of known size. -/
inductive InputExpr where
  /-- No collection dimension: a single ordinary application. -/
  | unit
  /-- One collection input with the given number of members. -/
  | collection (size : Nat)
  /-- `a * b`: every combination of the operands. -/
  | product (left right : InputExpr)
  /-- `a ~ b`: the operands paired member by member. -/
  | zip (left right : InputExpr)

namespace InputExpr

/-- The member combinations an expression denotes. -/
def combinations : InputExpr → List (List Nat)
  | unit => [[]]
  | collection size => (List.range size).map fun index => [index]
  | product left right =>
      (combinations left).flatMap fun first =>
        (combinations right).map fun second => first ++ second
  | zip left right =>
      List.zipWith (· ++ ·) (combinations left) (combinations right)

/-- The size polynomial of an expression, evaluated at the collection sizes. -/
def count : InputExpr → Nat
  | unit => 1
  | collection size => size
  | product left right => count left * count right
  | zip left _ => count left

/-- Zipped operands must have the same number of combinations (the checker's
`zip-size-mismatch` otherwise). -/
def WellSized : InputExpr → Prop
  | unit => True
  | collection _ => True
  | product left right => WellSized left ∧ WellSized right
  | zip left right =>
      WellSized left ∧ WellSized right ∧ count left = count right

/-- The number of enumerated combinations is the size polynomial. -/
theorem combinations_length (expression : InputExpr)
    (wellSized : WellSized expression) :
    (combinations expression).length = count expression := by
  induction expression with
  | unit => rfl
  | collection size => simp [combinations, count]
  | product left right leftHypothesis rightHypothesis =>
      obtain ⟨leftSized, rightSized⟩ := wellSized
      have leftLength := leftHypothesis leftSized
      have rightLength := rightHypothesis rightSized
      simp only [combinations, count, List.length_flatMap, List.length_map,
        rightLength]
      rw [sum_map_const, leftLength]
  | zip left right leftHypothesis rightHypothesis =>
      obtain ⟨leftSized, rightSized, sameCount⟩ := wellSized
      have leftLength := leftHypothesis leftSized
      have rightLength := rightHypothesis rightSized
      simp only [combinations, count, List.length_zipWith, leftLength,
        rightLength, sameCount, Nat.min_self]

/-- A product of collections, right-nested, as the checker builds `A * B * C`. -/
def productOf : List Nat → InputExpr
  | [] => unit
  | size :: rest => product (collection size) (productOf rest)

/-- It is the Cartesian expansion already formalised in `Expansion.lean`. -/
theorem count_productOf (sizes : List Nat) :
    count (productOf sizes) = cartesianExpansionCount sizes := by
  induction sizes with
  | nil => rfl
  | cons size rest hypothesis =>
      simp [productOf, count, cartesianExpansionCount, hypothesis]

/-- Nested expansion: a consumer expanded once per producer invocation. If every
consumer expansion has `inner` combinations, the total is `outer * inner`. -/
theorem nested_expansion_count (producer : InputExpr)
    (consumer : List Nat → InputExpr) (inner : Nat)
    (producerSized : WellSized producer)
    (consumerSized : ∀ combination, WellSized (consumer combination))
    (consumerCount : ∀ combination, count (consumer combination) = inner) :
    ((combinations producer).flatMap fun combination =>
        combinations (consumer combination)).length =
      count producer * inner := by
  rw [List.length_flatMap]
  have each :
      ∀ combination,
        (combinations (consumer combination)).length = inner := by
    intro combination
    rw [combinations_length _ (consumerSized combination),
      consumerCount combination]
  simp only [each]
  rw [sum_map_const, combinations_length _ producerSized]

/-- `(A ~ B) * C` with `|A| = |B| = 3` and `|C| = 4` has twelve combinations. -/
theorem grouped_zip_product_example :
    count (product (zip (collection 3) (collection 3)) (collection 4)) = 12 := by
  decide

end InputExpr

end Tect.Semantics
