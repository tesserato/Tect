namespace Tect.Properties

/-!
# Growth of cost polynomials

Mirror of `server/src/cost.rs`: a monomial is an exponent vector over a fixed
list of size symbols, a polynomial a list of `(coefficient, monomial)` terms,
sizes a vector aligned with the symbols. Costs have non-negative coefficients,
so they are monotone in every size; the big-O report drops dominated terms, which
is sound once every size is at least 1.
-/

/-- Exponent of each size symbol. -/
abbrev Monomial := List Nat

/-- Terms `(coefficient, monomial)` of a cost polynomial. -/
abbrev Polynomial := List (Nat × Monomial)

/-- Value of a monomial at the given sizes. -/
def evalMonomial (sizes : List Nat) (monomial : Monomial) : Nat :=
  (List.zipWith (fun size exponent => size ^ exponent) sizes monomial).foldr
    (· * ·) 1

/-- Value of a polynomial at the given sizes. -/
def evalPolynomial (sizes : List Nat) (polynomial : Polynomial) : Nat :=
  (polynomial.map fun term => term.1 * evalMonomial sizes term.2).foldr (· + ·) 0

/-- Pointwise `≤` on size vectors. -/
inductive LeAll : List Nat → List Nat → Prop
  | nil : LeAll [] []
  | cons {a b : Nat} {as bs : List Nat} : a ≤ b → LeAll as bs → LeAll (a :: as) (b :: bs)

/-- Larger sizes never lower a monomial. -/
theorem evalMonomial_mono {sizes larger : List Nat}
    (below : LeAll sizes larger) :
    ∀ monomial, evalMonomial sizes monomial ≤ evalMonomial larger monomial := by
  induction below with
  | nil => intro monomial; simp [evalMonomial]
  | cons sizeLe _ hypothesis =>
      intro monomial
      cases monomial with
      | nil => simp [evalMonomial]
      | cons exponent rest =>
          have tail := hypothesis rest
          simp only [evalMonomial, List.zipWith_cons_cons, List.foldr_cons] at *
          exact Nat.mul_le_mul (Nat.pow_le_pow_left sizeLe _) tail

/-- Larger sizes never lower a cost: costs are monotone in every size. -/
theorem evalPolynomial_mono {sizes larger : List Nat}
    (below : LeAll sizes larger) :
    ∀ polynomial, evalPolynomial sizes polynomial ≤ evalPolynomial larger polynomial
  | [] => by simp [evalPolynomial]
  | term :: rest => by
      have tail := evalPolynomial_mono below rest
      have head := evalMonomial_mono below term.2
      simp only [evalPolynomial, List.map_cons, List.foldr_cons] at *
      exact Nat.add_le_add (Nat.mul_le_mul_left _ head) tail

/-- Empty collections are read as having one member. -/
def clamp (sizes : List Nat) : List Nat := sizes.map (max · 1)

theorem leAll_clamp : ∀ sizes : List Nat,
    LeAll sizes (clamp sizes)
  | [] => .nil
  | _ :: rest => .cons (Nat.le_max_left _ _) (leAll_clamp rest)

/-- The cost at any sizes is at most the cost with every empty collection read
as having one member. The reported growth bound is stated at those sizes. -/
theorem cost_le_clamped (sizes : List Nat) (polynomial : Polynomial) :
    evalPolynomial sizes polynomial ≤ evalPolynomial (clamp sizes) polynomial :=
  evalPolynomial_mono (leAll_clamp sizes) polynomial

/-! ## The big-O report -/

theorem LeAll.refl : ∀ monomial : List Nat, LeAll monomial monomial
  | [] => .nil
  | _ :: rest => .cons (Nat.le_refl _) (LeAll.refl rest)

theorem LeAll.trans {a b c : List Nat} (first : LeAll a b) (second : LeAll b c) :
    LeAll a c := by
  induction first generalizing c with
  | nil => cases second; exact .nil
  | cons le _ hypothesis =>
      cases second with
      | cons le' rest => exact .cons (Nat.le_trans le le') (hypothesis rest)

/-- `LeAll` as a Boolean, so that the report's filter can be computed. -/
def leAllB : List Nat → List Nat → Bool
  | a :: as, b :: bs => decide (a ≤ b) && leAllB as bs
  | [], [] => true
  | _, _ => false

theorem leAllB_iff : ∀ {a b : List Nat}, leAllB a b = true ↔ LeAll a b
  | [], [] => by simp [leAllB, LeAll.nil]
  | [], _ :: _ => by
      simp only [leAllB, Bool.false_eq_true, false_iff]
      intro h; cases h
  | _ :: _, [] => by
      simp only [leAllB, Bool.false_eq_true, false_iff]
      intro h; cases h
  | a :: as, b :: bs => by
      simp only [leAllB, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨le, rest⟩
        exact .cons le (leAllB_iff.mp rest)
      · intro h
        cases h with
        | cons le rest => exact ⟨le, leAllB_iff.mpr rest⟩

/-- The terms of `Polynomial::big_o`: monomials no other monomial dominates. -/
def leading (polynomial : Polynomial) : List Monomial :=
  (polynomial.map (·.2)).filter fun monomial =>
    !(polynomial.any fun term =>
        term.2 != monomial && leAllB monomial term.2)

/-- Once every size is at least 1, a dominated monomial is no larger. -/
theorem evalMonomial_dominated {small big : List Nat} (below : LeAll small big) :
    ∀ sizes : List Nat, (∀ size ∈ sizes, 1 ≤ size) →
      evalMonomial sizes small ≤ evalMonomial sizes big := by
  induction below with
  | nil => intro sizes _; cases sizes <;> simp [evalMonomial]
  | cons le _ hypothesis =>
      intro sizes positive
      cases sizes with
      | nil => simp [evalMonomial]
      | cons size rest =>
          have head : size ^ _ ≤ size ^ _ :=
            Nat.pow_le_pow_right (positive size (by simp)) le
          have tail := hypothesis rest (fun s m => positive s (by simp [m]))
          simp only [evalMonomial, List.zipWith_cons_cons, List.foldr_cons] at *
          exact Nat.mul_le_mul head tail

/-- A strictly dominated monomial has a smaller degree. -/
theorem sum_lt_of_leAll_ne {a b : List Nat} (below : LeAll a b) (different : a ≠ b) :
    a.foldr (· + ·) 0 < b.foldr (· + ·) 0 := by
  induction below with
  | nil => exact absurd rfl different
  | @cons x y xs ys le rest hypothesis =>
      simp only [List.foldr_cons]
      by_cases tailEq : xs = ys
      · subst tailEq
        have headNe : x ≠ y := fun h => different (by rw [h])
        omega
      · have := hypothesis tailEq
        omega

/-- Sum of the exponents. -/
def degree (monomial : Monomial) : Nat := monomial.foldr (· + ·) 0

/-- An upper bound for every degree in the polynomial. -/
def totalDegree (polynomial : Polynomial) : Nat :=
  (polynomial.map fun term => degree term.2).foldr (· + ·) 0

theorem degree_le_totalDegree : ∀ (polynomial : Polynomial) (term : Nat × Monomial),
    term ∈ polynomial → degree term.2 ≤ totalDegree polynomial
  | [], term, member => by simp at member
  | head :: tail, term, member => by
      simp only [totalDegree, List.map_cons, List.foldr_cons]
      rcases List.mem_cons.mp member with rfl | inTail
      · omega
      · have := degree_le_totalDegree tail term inTail
        simp only [totalDegree] at this
        omega

/-- Every monomial is dominated by one the report keeps. -/
theorem dominated_by_leading (polynomial : Polynomial) :
    ∀ (measure : Nat) (monomial : Monomial),
      monomial ∈ polynomial.map (·.2) →
      totalDegree polynomial - degree monomial = measure →
        ∃ kept ∈ leading polynomial, LeAll monomial kept := by
  intro measure
  induction measure using Nat.strongRecOn with
  | _ measure hypothesis =>
      intro monomial member measureEq
      by_cases isLeading : monomial ∈ leading polynomial
      · exact ⟨monomial, isLeading, LeAll.refl _⟩
      · have notDominated :
            ¬ (!(polynomial.any fun term =>
                term.2 != monomial && leAllB monomial term.2)) = true := by
          intro h
          exact isLeading (List.mem_filter.mpr ⟨member, h⟩)
        simp only [Bool.not_eq_true', Bool.not_eq_false, List.any_eq_true,
          Bool.and_eq_true, bne_iff_ne, ne_eq] at notDominated
        obtain ⟨term, termMember, different, dominates⟩ := notDominated
        have below : LeAll monomial term.2 := leAllB_iff.mp dominates
        have smaller := sum_lt_of_leAll_ne below (Ne.symm different)
        have bounded := degree_le_totalDegree polynomial term termMember
        have termInMonomials : term.2 ∈ polynomial.map (·.2) :=
          List.mem_map.mpr ⟨term, termMember, rfl⟩
        obtain ⟨kept, keptLeading, keptAbove⟩ :=
          hypothesis (totalDegree polynomial - degree term.2)
            (by simp only [degree] at *; omega) term.2 termInMonomials rfl
        exact ⟨kept, keptLeading, below.trans keptAbove⟩

/-- Sum of the coefficients. -/
def coefficientSum (polynomial : Polynomial) : Nat :=
  (polynomial.map (·.1)).foldr (· + ·) 0

theorem evalPolynomial_le_of_each (sizes : List Nat) (bound : Nat) :
    ∀ polynomial : Polynomial,
      (∀ term ∈ polynomial, evalMonomial sizes term.2 ≤ bound) →
        evalPolynomial sizes polynomial ≤ coefficientSum polynomial * bound
  | [], _ => by simp [evalPolynomial, coefficientSum]
  | term :: rest, each => by
      have head := each term (by simp)
      have tail := evalPolynomial_le_of_each sizes bound rest
        (fun other member => each other (by simp [member]))
      simp only [evalPolynomial, coefficientSum, List.map_cons,
        List.foldr_cons] at *
      calc term.1 * evalMonomial sizes term.2 + _
          ≤ term.1 * bound + _ :=
            Nat.add_le_add (Nat.mul_le_mul_left _ head) tail
        _ = (term.1 + _) * bound := by rw [Nat.add_mul]

/-- **The big-O report is a sound growth bound.** With every size at least 1,
the cost is at most the sum of the coefficients times the sum of the leading
monomials, which is what `O(...)` states. -/
theorem bigO_sound (sizes : List Nat) (positive : ∀ size ∈ sizes, 1 ≤ size)
    (polynomial : Polynomial) :
    evalPolynomial sizes polynomial ≤
      coefficientSum polynomial *
        ((leading polynomial).map (evalMonomial sizes)).foldr (· + ·) 0 := by
  apply evalPolynomial_le_of_each
  intro term member
  have termInMonomials : term.2 ∈ polynomial.map (·.2) :=
    List.mem_map.mpr ⟨term, member, rfl⟩
  obtain ⟨kept, keptLeading, above⟩ :=
    dominated_by_leading polynomial _ term.2 termInMonomials rfl
  have le := evalMonomial_dominated above sizes positive
  have inSum : evalMonomial sizes kept ≤
      ((leading polynomial).map (evalMonomial sizes)).foldr (· + ·) 0 := by
    generalize leading polynomial = monomials at keptLeading
    induction monomials with
    | nil => simp at keptLeading
    | cons head tail hypothesis =>
        simp only [List.map_cons, List.foldr_cons]
        rcases List.mem_cons.mp keptLeading with rfl | inTail
        · omega
        · have := hypothesis inTail
          omega
  omega

/-- Together: at any sizes, empty collections read as one member. -/
theorem cost_bounded_by_bigO (sizes : List Nat) (polynomial : Polynomial) :
    evalPolynomial sizes polynomial ≤
      coefficientSum polynomial *
        ((leading polynomial).map (evalMonomial (clamp sizes))).foldr (· + ·) 0 := by
  have positive : ∀ size ∈ clamp sizes, 1 ≤ size := by
    intro size member
    obtain ⟨original, _, rfl⟩ := List.mem_map.mp member
    exact Nat.le_max_right _ _
  exact Nat.le_trans (cost_le_clamped sizes polynomial)
    (bigO_sound (clamp sizes) positive polynomial)

end Tect.Properties
