import VerifiedDifferentialTesting.Algebra.PolyCore
import VerifiedDifferentialTesting.Algebra.Sparsity
import VerifiedDifferentialTesting.Algebra.PrimeSeparation
import VerifiedDifferentialTesting.Algebra.Substitution
import VerifiedDifferentialTesting.HittingSet.Univariate

/-!
# Product Structure and Simultaneous Black-Box Hitting Set (Roadmap Task T17 / P5.1)

Formalizes the algebraic and black-box PIT theory of products of sparse multivariate
polynomials without expanding the potentially exponential `s^m` monomial product:

- **Part A (Integral Domain Product Characterization)**:
  - `mvPolyProd`: product of a list of multivariate polynomials in `MvPoly n`
  - `mvPolyProd_eval`, `mvPolyProd_eval_foldl`: evaluation homomorphism for products
  - `mvPolyProd_eq_zero_iff`, `mvPolyProd_ne_zero_iff`: integral domain characterization
    `∏ f_j = 0 ↔ ∃ j, f_j = 0` via `MvPoly.mul_eq_zero`

- **Part B (Simultaneous Product Hitting Set — T17)**:
  - `prodHittingSet n m d s`: computable universal hitting set combining simultaneous
    prime separation (`Algebra.exists_separating_prime_family`) with Descartes' positive-root
    simultaneous non-root bound (`HittingSet.exists_simultaneous_pos_nonroot`)
  - `prodHittingSet_complete`: completeness for any product of `≤ m` factors that are
    each `(d, s)`-bounded-sparse
  - `prodHittingSet_length`: exact polynomial cardinality
    `familyPrimeCount m n d s * (m * (s - 1) + 1)`, completely avoiding `s^m` blowup.

Zero external dependencies: pure Lean 4.36.0.
-/

namespace VerifiedDifferentialTesting.OpenProblems

open VerifiedDifferentialTesting.Algebra
open VerifiedDifferentialTesting.HittingSet

/-! ## Section 1: Elementary `Rat` and `List` Helpers -/

private theorem rat_list_prod_cons (a : Rat) (l : List Rat) :
    (a :: l).prod = a * l.prod := rfl

private theorem rat_list_prod_nil : ([] : List Rat).prod = 1 := rfl

private theorem rat_list_foldl_mul_shift (acc : Rat) (l : List Rat) :
    l.foldl (· * ·) acc = acc * l.prod := by
  induction l generalizing acc with
  | nil => simp [Rat.mul_one]
  | cons a rest ih =>
    simp only [List.foldl_cons, rat_list_prod_cons]
    rw [ih (acc * a), Rat.mul_assoc]

private theorem rat_list_prod_eq_foldl (l : List Rat) :
    l.prod = l.foldl (· * ·) 1 := by
  rw [rat_list_foldl_mul_shift, Rat.one_mul]

private theorem rat_list_prod_ne_zero (l : List Rat) (h : ∀ q ∈ l, q ≠ 0) :
    l.prod ≠ 0 := by
  induction l with
  | nil =>
    rw [rat_list_prod_nil]
    decide
  | cons a rest ih =>
    rw [rat_list_prod_cons]
    intro hmul
    rcases Rat.mul_eq_zero.mp hmul with ha | hrest
    · exact h a (List.mem_cons_self ..) ha
    · exact ih (fun q hq => h q (List.mem_cons_of_mem a hq)) hrest

private theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (h : ∀ x ∈ l, (f x).length = k) :
    (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]
    omega

private theorem posNatPoints_mono {a b : Nat} (h : a ≤ b) :
    ∀ u ∈ HittingSet.posNatPoints a, u ∈ HittingSet.posNatPoints b := by
  intro u hu
  rcases List.mem_map.mp hu with ⟨j, hj, rfl⟩
  have hlt : j < b := Nat.lt_of_lt_of_le (List.mem_range.mp hj) h
  exact List.mem_map.mpr ⟨j, List.mem_range.mpr hlt, rfl⟩

/-! ## Section 2: Part A — Integral Domain Product Characterization (`mvPolyProd`) -/

/-- Product of a list of `n`-variate canonical polynomials, with `[] ↦ 1`. (T17) -/
def mvPolyProd {n : Nat} : List (MvPoly n) → MvPoly n
  | [] => 1
  | f :: fs => f * mvPolyProd fs

@[simp]
theorem mvPolyProd_nil {n : Nat} : mvPolyProd ([] : List (MvPoly n)) = 1 := rfl

@[simp]
theorem mvPolyProd_cons {n : Nat} (f : MvPoly n) (fs : List (MvPoly n)) :
    mvPolyProd (f :: fs) = f * mvPolyProd fs := rfl

/-- Evaluation of a list product of polynomials equals the product of their evaluations. (T17) -/
theorem mvPolyProd_eval_prod {n : Nat} (fs : List (MvPoly n)) (x : Fin n → Rat) :
    (mvPolyProd fs).eval x = (fs.map (fun f => f.eval x)).prod := by
  induction fs with
  | nil => simp
  | cons f rest ih =>
    simp only [mvPolyProd_cons, MvPoly.eval_mul, List.map_cons, rat_list_prod_cons, ih]

/-- Evaluation of a list product of polynomials in `foldl` form. (T17) -/
theorem mvPolyProd_eval {n : Nat} (fs : List (MvPoly n)) (x : Fin n → Rat) :
    (mvPolyProd fs).eval x = (fs.map (fun f => f.eval x)).foldl (· * ·) 1 := by
  rw [mvPolyProd_eval_prod, rat_list_prod_eq_foldl]

private theorem mvPoly_one_ne_zero {n : Nat} : (1 : MvPoly n) ≠ 0 := by
  intro h
  have hc := congrArg (fun p : MvPoly n => p.coeff (Monomial.zero n)) h
  simp only [MvPoly.coeff_one, ↓reduceIte, MvPoly.coeff_zero] at hc
  exact absurd hc (by decide)

/-- **Integral Domain Product Characterization (T17 / P5.1)**:
a product of multivariate polynomials over `Rat` is identically zero iff at least one
factor is identically zero. -/
theorem mvPolyProd_eq_zero_iff {n : Nat} (fs : List (MvPoly n)) :
    mvPolyProd fs = 0 ↔ ∃ f ∈ fs, f = 0 := by
  induction fs with
  | nil =>
    simp only [mvPolyProd_nil, List.not_mem_nil, false_and, exists_false, iff_false]
    exact mvPoly_one_ne_zero
  | cons f rest ih =>
    rw [mvPolyProd_cons, MvPoly.mul_eq_zero, ih]
    constructor
    · rintro (rfl | ⟨g, hg, h0⟩)
      · exact ⟨0, List.mem_cons_self .., rfl⟩
      · exact ⟨g, List.mem_cons_of_mem f hg, h0⟩
    · rintro ⟨g, hg, rfl⟩
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact Or.inl rfl
      · exact Or.inr ⟨0, hg', rfl⟩

/-- Contrapositive of `mvPolyProd_eq_zero_iff`: a product is nonzero iff every factor is nonzero. -/
theorem mvPolyProd_ne_zero_iff {n : Nat} (fs : List (MvPoly n)) :
    mvPolyProd fs ≠ 0 ↔ ∀ f ∈ fs, f ≠ 0 := by
  rw [ne_eq, mvPolyProd_eq_zero_iff]
  constructor
  · intro hnot f hf hf0
    exact hnot ⟨f, hf, hf0⟩
  · rintro hall ⟨f, hf, hf0⟩
    exact hall f hf hf0

/-! ## Section 3: Part B — Simultaneous Black-Box Hitting Set for Products (T17 / P5.1) -/

/-- Computable universal hitting set for products of at most `m` factors in `n` variables,
where each factor is `(d, s)`-bounded-sparse. Avoids `s^m` expansion completely. (T17) -/
def prodHittingSet (n m d s : Nat) : List (Fin n → Rat) :=
  (Algebra.firstPrimes (Algebra.familyPrimeCount m n d s)).flatMap fun p =>
    (HittingSet.posNatPoints (m * (s - 1) + 1)).map fun u =>
      Algebra.substPoint n d p u

/-- **Exact Cardinality of `prodHittingSet` (T17)**:
polynomial in `n, m, s, bitWidth d` (completely avoiding `s^m` blowup). -/
theorem prodHittingSet_length (n m d s : Nat) :
    (prodHittingSet n m d s).length =
      Algebra.familyPrimeCount m n d s * (m * (s - 1) + 1) := by
  unfold prodHittingSet
  rw [length_flatMap_const _ _ (m * (s - 1) + 1)]
  · rw [Algebra.firstPrimes_length]
  · intro p _
    rw [List.length_map, HittingSet.posNatPoints_length]

/-- **Simultaneous Product Hitting Theorem (T17 / P5.1)**:
for any list `fs` of at most `m` multivariate polynomials over `Rat`, each `(d, s)`-bounded-sparse,
their product `mvPolyProd fs` is identically zero iff it vanishes on every point of
`prodHittingSet n m d s`. -/
theorem prodHittingSet_complete {n m d s : Nat} (fs : List (MvPoly n))
    (hm : fs.length ≤ m)
    (hfs : ∀ f ∈ fs, f.IsBoundedSparse d s) :
    mvPolyProd fs = 0 ↔ ∀ x ∈ prodHittingSet n m d s, (mvPolyProd fs).eval x = 0 := by
  constructor
  · intro hzero x _
    rw [hzero, MvPoly.eval_zero]
  · intro hall
    apply Decidable.byContradiction
    intro hne
    have hfactors_ne : ∀ f ∈ fs, f ≠ 0 := (mvPolyProd_ne_zero_iff fs).mp hne
    -- Step 1: Simultaneously separate the supports of all factors `f ∈ fs` with ONE prime `p`
    let As : List (List (Fin n → Nat)) := fs.map (fun f => f.support.map Monomial.get)
    have hAs_len : As.length ≤ m := by
      simpa [As] using hm
    have hAs_card : ∀ A ∈ As, A.length ≤ s := by
      intro A hA
      rcases List.mem_map.mp hA with ⟨f, hf, rfl⟩
      have hsp : f.sparsity ≤ s := (hfs f hf).2
      simpa [MvPoly.support, MvPoly.sparsity] using hsp
    have hAs_deg : ∀ A ∈ As, ∀ a ∈ A, ∀ i, a i ≤ d := by
      intro A hA a ha i
      rcases List.mem_map.mp hA with ⟨f, hf, rfl⟩
      rcases List.mem_map.mp ha with ⟨mon, hmon, rfl⟩
      exact (hfs f hf).1 mon hmon i
    rcases Algebra.exists_separating_prime_family m n d s As hAs_len hAs_card hAs_deg with
      ⟨p, hp_mem, hsep⟩
    -- Step 2: Every substituted univariate factor `substPoly d p f` is nonzero and `s`-sparse
    let gs : List UniPoly := fs.map (Algebra.substPoly d p)
    have hgs_sp : ∀ g ∈ gs, g.sparsity ≤ s := by
      intro g hg
      rcases List.mem_map.mp hg with ⟨f, hf, rfl⟩
      exact Nat.le_trans (Algebra.substPoly_sparsity_le d p f) (hfs f hf).2
    have hgs_ne : ∀ g ∈ gs, g ≠ 0 := by
      intro g hg
      rcases List.mem_map.mp hg with ⟨f, hf, rfl⟩
      apply Algebra.substPoly_ne_zero_of_collision_free d p f (hfactors_ne f hf)
      intro m₁ hm₁ m₂ hm₂ hne_m
      have hA_mem : f.support.map Monomial.get ∈ As :=
        List.mem_map.mpr ⟨f, hf, rfl⟩
      apply hsep (f.support.map Monomial.get) hA_mem
        m₁.get (List.mem_map.mpr ⟨m₁, hm₁, rfl⟩)
        m₂.get (List.mem_map.mpr ⟨m₂, hm₂, rfl⟩)
      intro hget
      exact hne_m (Monomial.ext (fun i => congrFun hget i))
    -- Step 3: Simultaneously avoid all positive roots of all `g ∈ gs` with ONE `u`
    rcases HittingSet.exists_simultaneous_pos_nonroot gs s hgs_sp hgs_ne with
      ⟨u, hu_mem_gs, hu_nonroot⟩
    have hlen_le : gs.length * (s - 1) + 1 ≤ m * (s - 1) + 1 := by
      have hgs_len : gs.length ≤ m := by simpa [gs] using hm
      exact Nat.add_le_add_right (Nat.mul_le_mul_right (s - 1) hgs_len) 1
    have hu_mem : u ∈ HittingSet.posNatPoints (m * (s - 1) + 1) :=
      posNatPoints_mono hlen_le u hu_mem_gs
    -- Step 4: Evaluate the product at `substPoint n d p u ∈ prodHittingSet n m d s`
    let x := Algebra.substPoint n d p u
    have hx_mem : x ∈ prodHittingSet n m d s := by
      unfold prodHittingSet
      exact List.mem_flatMap.mpr ⟨p, hp_mem, List.mem_map.mpr ⟨u, hu_mem, rfl⟩⟩
    have hzero_x : (mvPolyProd fs).eval x = 0 := hall x hx_mem
    have hne_x : (mvPolyProd fs).eval x ≠ 0 := by
      rw [mvPolyProd_eval_prod]
      apply rat_list_prod_ne_zero
      intro q hq
      rcases List.mem_map.mp hq with ⟨f, hf, rfl⟩
      change f.eval (Algebra.substPoint n d p u) ≠ 0
      rw [← Algebra.eval_substPoly d p f u]
      exact hu_nonroot (Algebra.substPoly d p f) (List.mem_map.mpr ⟨f, hf, rfl⟩)
    exact hne_x hzero_x

end VerifiedDifferentialTesting.OpenProblems
