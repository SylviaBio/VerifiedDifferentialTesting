import VerifiedDifferentialTesting.Algebra.PolyCore
import VerifiedDifferentialTesting.Algebra.Kronecker
import VerifiedDifferentialTesting.Algebra.Sparsity
import VerifiedDifferentialTesting.Algebra.PrimeSeparation
import VerifiedDifferentialTesting.Algebra.Substitution
import VerifiedDifferentialTesting.HittingSet.Univariate
import VerifiedDifferentialTesting.Semantics.Syntax
import VerifiedDifferentialTesting.Semantics.Evaluation
import VerifiedDifferentialTesting.Semantics.PolynomialSemantics
import VerifiedDifferentialTesting.Semantics.Equivalence
import VerifiedDifferentialTesting.OpenProblems.Cancellation

/-!
# Structured Depth-4 PIT Hitting Set and Extended Equivalence (Roadmap Tasks T19a, T19b, T19c, T20 / P5.3–P5.6)

Formalizes variable-partitioned depth-4 (`ΣΠΣΠ`) arithmetic programs (`BlockSumOfProducts`)
with `m` disjoint variable blocks of size `b` (`m * b` total variables) and `k` additive
product terms, and proves the complete P5 structured hitting-set pipeline:

- **Model & Polynomial Semantics**:
  - `BlockSumOfProducts m b k`, `evalBlockSOP`, `toMvPolyBlockSOP`
  - `evalBlockSOP_eq_polynomial_eval` and `evalBlockSOP_eq_zero_all_iff`
- **T19a (Structure-Preserving Simultaneous Block Substitution)**:
  - `blockSubstPoint`, `blockSubstFactors`, `eval_sumProdMvPoly_blockSubst`
  - `blockSubst_ne_zero_of_collision_free`: preserves non-zeroness even under arbitrary
    cancellation among the `k` terms
  - `exists_prime_blockSubst_ne_zero`: universal prime existence in
    `Algebra.firstPrimes (Algebra.familyPrimeCount m b d (k * s))`
- **T19b (Structured Universal Hitting Set)**:
  - `structuredHittingSet m b d s k`
  - `structuredHittingSet_complete`: black-box completeness for `BlockSumOfProducts m b k`
- **T19c (Cardinality, Magnitude, and Bit-Length Bounds)**:
  - `structuredHittingSet_length_le`:
    `≤ familyPrimeCount m b d (k * s) * (k * m * (s - 1) + 1) * (m * (k * s) + 1) ^ (k - 1)`
    (no `s^m` exponential blowup; polynomial in `m, b, s, bitWidth d` for every constant `k`)
  - `structuredHittingSet_coord_bound` and `structuredHittingSet_bitWidth_bound`
- **T20 (Extended Equivalence Theorem for Variable-Partitioned Depth-4 Programs)**:
  - `BlockSumOfProducts.sub` (preserving `(d, s)`-bounded-sparsity of every factor)
  - `block_differential_testing_complete`: differential testing equivalence for `P` (`k₁` terms)
    vs `Q` (`k₂` terms) using `structuredHittingSet m b d s (k₁ + k₂)`
  - `factorized_differential_testing_complete`: specialization to `k₁ = k₂ = 1` (e.g., E06
    factorized products `∏_{j=1}^m f_j(x^{(j)})`) with polynomial hitting set of size
    `≤ familyPrimeCount m b d (2 * s) * (2 * m * (s - 1) + 1) * (2 * m * s + 1)`.

Zero external dependencies: pure Lean 4.36.0.
-/

namespace VerifiedDifferentialTesting.OpenProblems

open VerifiedDifferentialTesting.Algebra
open VerifiedDifferentialTesting.HittingSet
open VerifiedDifferentialTesting.Semantics

/-! ## Section 1: Block Index Bijection `Fin m × Fin b ↔ Fin (m * b)` -/

private theorem pos_of_fin_mul {m b : Nat} (idx : Fin (m * b)) : 0 < b := by
  cases b with
  | zero =>
    have h := idx.isLt
    simp at h
  | succ _ => exact Nat.succ_pos _

/-- Flattened index `j * b + r` in `Fin (m * b)` for block `j : Fin m` and offset `r : Fin b`. -/
def blockIdx {m b : Nat} (j : Fin m) (r : Fin b) : Fin (m * b) :=
  ⟨j.val * b + r.val, by
    have h1 : (j.val + 1) * b ≤ m * b := Nat.mul_le_mul_right b j.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega⟩

/-- Block index `idx / b` of a flattened coordinate `idx : Fin (m * b)`. -/
def blockOf {m b : Nat} (idx : Fin (m * b)) : Fin m :=
  ⟨idx.val / b, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm m b))⟩

/-- Within-block coordinate `idx % b` of a flattened coordinate `idx : Fin (m * b)`. -/
def coordOf {m b : Nat} (idx : Fin (m * b)) : Fin b :=
  ⟨idx.val % b, Nat.mod_lt idx.val (pos_of_fin_mul idx)⟩

@[simp]
theorem blockOf_blockIdx {m b : Nat} (j : Fin m) (r : Fin b) :
    blockOf (blockIdx j r) = j := by
  apply Fin.ext
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le r.val) r.isLt
  simp only [blockOf, blockIdx]
  rw [Nat.mul_comm j.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt r.isLt, Nat.add_zero]

@[simp]
theorem coordOf_blockIdx {m b : Nat} (j : Fin m) (r : Fin b) :
    coordOf (blockIdx j r) = r := by
  apply Fin.ext
  simp only [coordOf, blockIdx]
  rw [Nat.mul_comm j.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]

@[simp]
theorem blockIdx_blockOf_coordOf {m b : Nat} (idx : Fin (m * b)) :
    blockIdx (blockOf idx) (coordOf idx) = idx := by
  apply Fin.ext
  simp only [blockIdx, blockOf, coordOf]
  rw [Nat.mul_comm (idx.val / b) b]
  exact Nat.div_add_mod idx.val b

/-- Flatten a block-structured point `x : Fin m → Fin b → Rat` to `Fin (m * b) → Rat`. -/
def flattenPoint {m b : Nat} (x : Fin m → Fin b → Rat) : Fin (m * b) → Rat :=
  fun idx => x (blockOf idx) (coordOf idx)

/-- Unflatten a point `y : Fin (m * b) → Rat` into block-structured form `Fin m → Fin b → Rat`. -/
def unflattenPoint {m b : Nat} (y : Fin (m * b) → Rat) : Fin m → Fin b → Rat :=
  fun j r => y (blockIdx j r)

@[simp]
theorem flattenPoint_blockIdx {m b : Nat} (x : Fin m → Fin b → Rat) (j : Fin m) (r : Fin b) :
    flattenPoint x (blockIdx j r) = x j r := by
  simp [flattenPoint]

@[simp]
theorem unflattenPoint_flattenPoint {m b : Nat} (x : Fin m → Fin b → Rat) :
    unflattenPoint (flattenPoint x) = x := by
  funext j r
  simp [unflattenPoint, flattenPoint]

@[simp]
theorem flattenPoint_unflattenPoint {m b : Nat} (y : Fin (m * b) → Rat) :
    flattenPoint (unflattenPoint y) = y := by
  funext idx
  simp [flattenPoint, unflattenPoint]

/-! ## Section 2: Block Product Decomposition and Disjoint Block Polynomial Lifting -/

private theorem rat_prod_cons_local (a : Rat) (l : List Rat) :
    (a :: l).prod = a * l.prod := rfl

private theorem rat_prod_map_congr_local {α : Type} (l : List α) (f g : α → Rat)
    (h : ∀ x ∈ l, f x = g x) : (l.map f).prod = (l.map g).prod := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [List.map_cons, List.map_cons, rat_prod_cons_local, rat_prod_cons_local,
      h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem finProd_cast {n₁ n₂ : Nat} (h : n₁ = n₂) (f : Fin n₁ → Rat) :
    finProd f = finProd (fun i : Fin n₂ => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h
  rfl

private theorem finProd_add_split {a c : Nat} (f : Fin (a + c) → Rat) :
    finProd f =
      finProd (fun i : Fin a => f ⟨i.val, by omega⟩) *
      finProd (fun j : Fin c => f ⟨a + j.val, by omega⟩) := by
  induction a with
  | zero =>
    rw [finProd_zero, Rat.one_mul, finProd_cast (Nat.zero_add c)]
    apply finProd_congr
    intro j
    congr 1
    apply Fin.ext
    simp
  | succ a ih =>
    have hsucc : a + 1 + c = (a + c) + 1 := by omega
    rw [finProd_cast hsucc, finProd_succ, finProd_succ, Rat.mul_assoc]
    congr 1
    rw [ih (fun idx : Fin (a + c) => f ⟨idx.succ.val, by omega⟩)]
    congr 1
    apply finProd_congr
    intro j
    congr 1
    apply Fin.ext
    simp only [Fin.val_succ]
    omega

private theorem finProd_block {m b : Nat} (f : Fin (m * b) → Rat) :
    finProd f = finProd (fun j : Fin m => finProd (fun r : Fin b => f (blockIdx j r))) := by
  induction m with
  | zero =>
    have h0 : 0 * b = 0 := Nat.zero_mul b
    rw [finProd_cast h0, finProd_zero, finProd_zero]
  | succ m ih =>
    have hsplit : (m + 1) * b = b + m * b := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [finProd_cast hsplit, finProd_add_split, finProd_succ]
    congr 1
    · apply finProd_congr
      intro r
      congr 1
      apply Fin.ext
      simp [blockIdx]
    · rw [ih]
      apply finProd_congr
      intro j
      apply finProd_congr
      intro r
      congr 1
      apply Fin.ext
      simp only [blockIdx, Fin.val_succ]
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Extract the `j`-th block monomial of `M : Monomial (m * b)`. -/
def blockSlice {m b : Nat} (M : Monomial (m * b)) (j : Fin m) : Monomial b :=
  Monomial.ofFn (fun r => M.get (blockIdx j r))

@[simp]
theorem blockSlice_get {m b : Nat} (M : Monomial (m * b)) (j : Fin m) (r : Fin b) :
    (blockSlice M j).get r = M.get (blockIdx j r) := by
  simp [blockSlice]

/-- Lift a block monomial `α : Monomial b` into block `j : Fin m` of `Monomial (m * b)`. -/
def liftBlockMonomial {m b : Nat} (j : Fin m) (α : Monomial b) : Monomial (m * b) :=
  Monomial.ofFn (fun idx => if blockOf idx = j then α.get (coordOf idx) else 0)

@[simp]
theorem liftBlockMonomial_get {m b : Nat} (j : Fin m) (α : Monomial b) (idx : Fin (m * b)) :
    (liftBlockMonomial j α).get idx = if blockOf idx = j then α.get (coordOf idx) else 0 := by
  simp [liftBlockMonomial]

theorem blockSlice_liftBlockMonomial {m b : Nat} (j j' : Fin m) (α : Monomial b) :
    blockSlice (liftBlockMonomial j α) j' = if j' = j then α else Monomial.zero b := by
  apply Monomial.ext
  intro r
  by_cases hj : j' = j
  · subst hj
    simp
  · simp [hj]

theorem liftBlockMonomial_eval_flatten {m b : Nat} (j : Fin m) (α : Monomial b)
    (x : Fin m → Fin b → Rat) :
    (liftBlockMonomial j α).eval (flattenPoint x) = α.eval (x j) := by
  change finProd (fun idx : Fin (m * b) =>
    (flattenPoint x idx) ^ ((liftBlockMonomial j α).get idx)) = _
  rw [finProd_block]
  calc
    finProd (fun j' => finProd (fun r =>
        (flattenPoint x (blockIdx j' r)) ^ ((liftBlockMonomial j α).get (blockIdx j' r))))
        = finProd (fun j' => if j' = j then α.eval (x j) else (1 : Rat)) := by
          apply finProd_congr
          intro j'
          by_cases hj : j' = j
          · subst hj
            simp only [↓reduceIte]
            unfold Monomial.eval finProd
            apply rat_prod_map_congr_local
            intro r _
            simp
          · simp only [hj, ↓reduceIte]
            unfold finProd
            calc ((List.finRange b).map (fun r =>
                    (flattenPoint x (blockIdx j' r)) ^ ((liftBlockMonomial j α).get (blockIdx j' r)))).prod
                = ((List.finRange b).map (fun _ => (1 : Rat))).prod := by
                  apply rat_prod_map_congr_local
                  intro r _
                  simp [hj, Rat.pow_zero]
              _ = 1 := by
                  induction List.finRange b with
                  | nil => rfl
                  | cons _ _ ih => rw [List.map_cons, rat_prod_cons_local, ih, Rat.mul_one]
    _ = α.eval (x j) := finProd_ite_eq j (α.eval (x j))

/-- Lift a `b`-variate polynomial `f : MvPoly b` into block `j : Fin m` of `MvPoly (m * b)`. -/
def liftBlockPoly {m b : Nat} (j : Fin m) (f : MvPoly b) : MvPoly (m * b) :=
  MvPoly.ofTerms (f.terms.map (fun (α, c) => (liftBlockMonomial j α, c)))

theorem liftBlockPoly_eval_flatten {m b : Nat} (j : Fin m) (f : MvPoly b)
    (x : Fin m → Fin b → Rat) :
    (liftBlockPoly j f).eval (flattenPoint x) = f.eval (x j) := by
  unfold liftBlockPoly
  rw [MvPoly.eval_ofTerms, MvPoly.eval_eq_sum, List.map_map]
  apply rat_sum_map_congr
  intro p _
  rcases p with ⟨α, c⟩
  simp only [Function.comp_apply, liftBlockMonomial_eval_flatten]

/-- Replace block `j₀` of `M : Monomial (m * b)` with `Monomial.zero b`. -/
private def zeroBlock {m b : Nat} (j₀ : Fin m) (M : Monomial (m * b)) : Monomial (m * b) :=
  Monomial.ofFn (fun idx => if blockOf idx = j₀ then 0 else M.get idx)

@[simp]
private theorem blockSlice_zeroBlock {m b : Nat} (j₀ j : Fin m) (M : Monomial (m * b)) :
    blockSlice (zeroBlock j₀ M) j = if j = j₀ then Monomial.zero b else blockSlice M j := by
  apply Monomial.ext
  intro r
  by_cases hj : j = j₀
  · subst hj; simp [zeroBlock]
  · simp [zeroBlock, hj]

private theorem lookup_eq_sum_ite_mv {n : Nat} {l : List (Monomial n × Rat)}
    (hs : SparseAssoc.Sorted l) (k : Monomial n) :
    SparseAssoc.lookup l k = (l.map (fun p => if p.1 = k then p.2 else 0)).sum := by
  induction l with
  | nil => simp [SparseAssoc.lookup]
  | cons p rest ih =>
    rcases p with ⟨k', c⟩
    rw [SparseAssoc.sorted_cons] at hs
    simp only [SparseAssoc.lookup, List.map_cons, List.sum_cons]
    by_cases heq : k' = k
    · subst heq
      simp only [↓reduceIte]
      have htail : (rest.map (fun q => if q.1 = k' then q.2 else 0)).sum = 0 := by
        apply rat_sum_map_eq_zero
        intro q hq
        have hlt := hs.1 q hq
        have hne : q.1 ≠ k' := fun h => Monomial.lt_irrefl k' (h ▸ hlt)
        simp [hne]
      rw [htail, Rat.add_zero]
    · simp only [heq, ↓reduceIte, Rat.zero_add]
      exact ih hs.2

private theorem liftBlockPoly_coeff_of_zeros {m b : Nat} (j₀ : Fin m) (f : MvPoly b)
    (M : Monomial (m * b)) (hzeros : ∀ j : Fin m, j ≠ j₀ → blockSlice M j = Monomial.zero b) :
    (liftBlockPoly j₀ f).coeff M = f.coeff (blockSlice M j₀) := by
  unfold liftBlockPoly
  rw [MvPoly.coeff_ofTerms, List.map_map, MvPoly.coeff, lookup_eq_sum_ite_mv f.sorted]
  apply rat_sum_map_congr
  intro p _
  rcases p with ⟨α, c⟩
  simp only [Function.comp_apply]
  have hiff : liftBlockMonomial j₀ α = M ↔ α = blockSlice M j₀ := by
    constructor
    · intro h
      have hs := congrArg (fun mon => blockSlice mon j₀) h
      simpa [blockSlice_liftBlockMonomial] using hs
    · intro h
      apply Monomial.ext
      intro idx
      rw [← blockIdx_blockOf_coordOf idx]
      have h1 : (liftBlockMonomial j₀ α).get (blockIdx (blockOf idx) (coordOf idx)) =
          (blockSlice (liftBlockMonomial j₀ α) (blockOf idx)).get (coordOf idx) :=
        (blockSlice_get _ _ _).symm
      rw [h1, blockSlice_liftBlockMonomial]
      by_cases hb : blockOf idx = j₀
      · subst hb
        simp [h]
      · have hM0 := congrArg (fun mon => mon.get (coordOf idx)) (hzeros (blockOf idx) hb)
        simp only [blockSlice_get, blockIdx_blockOf_coordOf, Monomial.get_zero] at hM0
        simp [hb, hM0]
  by_cases hα : α = blockSlice M j₀
  · subst hα
    have hm : liftBlockMonomial j₀ (blockSlice M j₀) = M := hiff.mpr rfl
    simp only [hm, ↓reduceIte]
  · have hm : liftBlockMonomial j₀ α ≠ M := fun h => hα (hiff.mp h)
    simp only [hα, hm, ↓reduceIte]

private theorem liftBlockPoly_coeff_eq_zero_of_ne {m b : Nat} (j₀ : Fin m) (f : MvPoly b)
    (M : Monomial (m * b)) {j : Fin m} (hne : j ≠ j₀) (hj : blockSlice M j ≠ Monomial.zero b) :
    (liftBlockPoly j₀ f).coeff M = 0 := by
  unfold liftBlockPoly
  rw [MvPoly.coeff_ofTerms, List.map_map]
  apply rat_sum_map_eq_zero
  intro p _
  rcases p with ⟨α, c⟩
  simp only [Function.comp_apply]
  have hne_m : liftBlockMonomial j₀ α ≠ M := by
    intro h
    have hs := congrArg (fun mon => blockSlice mon j) h
    rw [blockSlice_liftBlockMonomial] at hs
    simp only [hne, ↓reduceIte] at hs
    exact hj hs.symm
  simp only [hne_m, ↓reduceIte]

private theorem liftBlockPoly_support_zero_other {m b : Nat} (j₀ : Fin m) (f : MvPoly b)
    {M : Monomial (m * b)} (hM : M ∈ (liftBlockPoly j₀ f).support) :
    ∀ j : Fin m, j ≠ j₀ → blockSlice M j = Monomial.zero b := by
  intro j hne
  apply Decidable.byContradiction
  intro hj
  have h0 := liftBlockPoly_coeff_eq_zero_of_ne j₀ f M hne hj
  exact ((MvPoly.mem_support_iff (liftBlockPoly j₀ f) M).mp hM) h0

private theorem coeff_mul_liftBlockPoly {m b : Nat} (j₀ : Fin m) (f₀ : MvPoly b)
    (h : MvPoly (m * b)) (hh : ∀ B ∈ h.support, blockSlice B j₀ = Monomial.zero b)
    (M : Monomial (m * b)) :
    (liftBlockPoly j₀ f₀ * h).coeff M = f₀.coeff (blockSlice M j₀) * h.coeff (zeroBlock j₀ M) := by
  let p := liftBlockPoly j₀ f₀
  change SparseAssoc.lookup (SparseAssoc.mulList p.terms h.terms) M = _
  rw [SparseAssoc.lookup_mulList p.terms h.sorted M]
  have hinner :
      (p.terms.map (fun q =>
        (h.terms.map (fun r => if q.1.add r.1 = M then q.2 * r.2 else 0)).sum)).sum =
      (p.terms.map (fun q =>
        (if q.1 = liftBlockMonomial j₀ (blockSlice M j₀) then q.2 else 0) *
          (h.terms.map (fun r => if r.1 = zeroBlock j₀ M then r.2 else 0)).sum)).sum := by
    apply rat_sum_map_congr
    intro q hq
    have hq_sup : q.1 ∈ p.support := List.mem_map.mpr ⟨q, hq, rfl⟩
    have hq_other : ∀ j, j ≠ j₀ → blockSlice q.1 j = Monomial.zero b :=
      liftBlockPoly_support_zero_other j₀ f₀ hq_sup
    rw [← rat_sum_map_mul_left]
    apply rat_sum_map_congr
    intro r hr
    have hr_sup : r.1 ∈ h.support := List.mem_map.mpr ⟨r, hr, rfl⟩
    have hr_j0 : blockSlice r.1 j₀ = Monomial.zero b := hh r.1 hr_sup
    have hiff : q.1.add r.1 = M ↔
        q.1 = liftBlockMonomial j₀ (blockSlice M j₀) ∧ r.1 = zeroBlock j₀ M := by
      constructor
      · intro hadd
        constructor
        · apply Monomial.ext
          intro idx
          by_cases hb : blockOf idx = j₀
          · have hgi := congrArg (fun mon => mon.get idx) hadd
            have hr0 : r.1.get idx = 0 := by
              have := congrArg (fun mon => mon.get (coordOf idx)) hr_j0
              simp only [blockSlice_get, Monomial.get_zero] at this
              rw [← hb, blockIdx_blockOf_coordOf] at this
              exact this
            simp only [Monomial.get_add, hr0, Nat.add_zero] at hgi
            simp only [liftBlockMonomial_get, hb, ↓reduceIte, blockSlice_get]
            rw [← hb, blockIdx_blockOf_coordOf]
            exact hgi
          · have hq0 := congrArg (fun mon => mon.get (coordOf idx)) (hq_other (blockOf idx) hb)
            simp only [blockSlice_get, blockIdx_blockOf_coordOf, Monomial.get_zero] at hq0
            simp only [liftBlockMonomial_get, hb, ↓reduceIte]
            exact hq0
        · apply Monomial.ext
          intro idx
          by_cases hb : blockOf idx = j₀
          · have hr0 := congrArg (fun mon => mon.get (coordOf idx)) hr_j0
            simp only [blockSlice_get, Monomial.get_zero] at hr0
            rw [← hb, blockIdx_blockOf_coordOf] at hr0
            simp only [zeroBlock, Monomial.get_ofFn, hb, ↓reduceIte]
            exact hr0
          · have hgi := congrArg (fun mon => mon.get idx) hadd
            have hq0 := congrArg (fun mon => mon.get (coordOf idx)) (hq_other (blockOf idx) hb)
            simp only [blockSlice_get, blockIdx_blockOf_coordOf, Monomial.get_zero] at hq0
            simp only [Monomial.get_add, hq0, Nat.zero_add] at hgi
            simp only [zeroBlock, Monomial.get_ofFn, hb, ↓reduceIte]
            exact hgi
      · rintro ⟨hqeq, hreq⟩
        apply Monomial.ext
        intro idx
        rw [hqeq, hreq]
        by_cases hb : blockOf idx = j₀
        · simp only [Monomial.get_add, liftBlockMonomial_get, zeroBlock, Monomial.get_ofFn,
            hb, ↓reduceIte, Nat.add_zero, blockSlice_get]
          rw [← hb, blockIdx_blockOf_coordOf]
        · simp only [Monomial.get_add, liftBlockMonomial_get, zeroBlock, Monomial.get_ofFn,
            hb, ↓reduceIte, Nat.zero_add]
    by_cases h1 : q.1 = liftBlockMonomial j₀ (blockSlice M j₀)
    · by_cases h2 : r.1 = zeroBlock j₀ M
      · have hadd : q.1.add r.1 = M := hiff.mpr ⟨h1, h2⟩
        simp only [hadd, ↓reduceIte]
        simp only [h1, h2, ↓reduceIte]
      · have hadd : q.1.add r.1 ≠ M := fun ha => h2 (hiff.mp ha).2
        simp only [hadd, ↓reduceIte]
        simp only [h1, h2, ↓reduceIte, Rat.mul_zero]
    · have hadd : q.1.add r.1 ≠ M := fun ha => h1 (hiff.mp ha).1
      simp only [hadd, ↓reduceIte]
      simp only [h1, ↓reduceIte, Rat.zero_mul]
  change (p.terms.map (fun q =>
    (h.terms.map (fun r => if q.1.add r.1 = M then q.2 * r.2 else 0)).sum)).sum = _
  rw [hinner, rat_sum_map_mul_right]
  have hp_coeff :
      (p.terms.map (fun q => if q.1 = liftBlockMonomial j₀ (blockSlice M j₀) then q.2 else 0)).sum =
        p.coeff (liftBlockMonomial j₀ (blockSlice M j₀)) :=
    (lookup_eq_sum_ite_mv p.sorted _).symm
  have hh_coeff :
      (h.terms.map (fun r => if r.1 = zeroBlock j₀ M then r.2 else 0)).sum =
        h.coeff (zeroBlock j₀ M) :=
    (lookup_eq_sum_ite_mv h.sorted _).symm
  rw [hp_coeff, hh_coeff]
  have hp_eq : p.coeff (liftBlockMonomial j₀ (blockSlice M j₀)) = f₀.coeff (blockSlice M j₀) := by
    have h0 := liftBlockPoly_coeff_of_zeros j₀ f₀ (liftBlockMonomial j₀ (blockSlice M j₀))
      (fun j hj => by simp [blockSlice_liftBlockMonomial, hj])
    simpa [p, blockSlice_liftBlockMonomial] using h0
  rw [hp_eq]

private theorem mvPolyFinProd_list_liftBlockPoly_coeff {m b : Nat}
    (js : List (Fin m)) (hnd : js.Nodup) (f : Fin m → MvPoly b) (M : Monomial (m * b)) :
    (js.foldr (fun j acc => liftBlockPoly j (f j) * acc) 1).coeff M =
      if ∀ j : Fin m, j ∉ js → blockSlice M j = Monomial.zero b then
        (js.map (fun j => (f j).coeff (blockSlice M j))).prod
      else 0 := by
  induction js generalizing M with
  | nil =>
    simp only [List.foldr_nil, MvPoly.coeff_one, List.not_mem_nil, not_false_eq_true,
      forall_const, List.map_nil]
    have hiff : Monomial.zero (m * b) = M ↔ ∀ j : Fin m, blockSlice M j = Monomial.zero b := by
      constructor
      · rintro rfl j
        apply Monomial.ext; intro r; simp
      · intro h
        apply Monomial.ext; intro idx
        have h1 := congrArg (fun mon => mon.get (coordOf idx)) (h (blockOf idx))
        simp only [blockSlice_get, blockIdx_blockOf_coordOf, Monomial.get_zero] at h1
        simp [h1]
    by_cases h : ∀ j : Fin m, blockSlice M j = Monomial.zero b
    · have hz : Monomial.zero (m * b) = M := hiff.mpr h
      simp [h, hz]
    · have hz : Monomial.zero (m * b) ≠ M := fun heq => h (hiff.mp heq)
      simp [h, hz]
  | cons j₀ rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hj0_not, hrest_nd⟩
    simp only [List.foldr_cons]
    let h := rest.foldr (fun j acc => liftBlockPoly j (f j) * acc) 1
    have hh : ∀ B ∈ h.support, blockSlice B j₀ = Monomial.zero b := by
      intro B hB
      have hB_nz : h.coeff B ≠ 0 := (MvPoly.mem_support_iff h B).mp hB
      have hihB := ih hrest_nd B
      change h.coeff B = _ at hihB
      rw [hihB] at hB_nz
      split at hB_nz
      · rename_i hcond
        exact hcond j₀ hj0_not
      · exact absurd rfl hB_nz
    rw [coeff_mul_liftBlockPoly j₀ (f j₀) h hh M]
    have hih_zero := ih hrest_nd (zeroBlock j₀ M)
    change h.coeff (zeroBlock j₀ M) = _ at hih_zero
    rw [hih_zero]
    have hcond_iff :
        (∀ j : Fin m, j ∉ rest → blockSlice (zeroBlock j₀ M) j = Monomial.zero b) ↔
          (∀ j : Fin m, j ∉ j₀ :: rest → blockSlice M j = Monomial.zero b) := by
      constructor
      · intro h1 j hj
        have hne : j ≠ j₀ := fun heq => hj (heq ▸ List.mem_cons_self ..)
        have hnotr : j ∉ rest := fun hr => hj (List.mem_cons_of_mem j₀ hr)
        have hget := h1 j hnotr
        simpa [hne] using hget
      · intro h2 j hj
        by_cases heq : j = j₀
        · subst heq; simp
        · simp only [blockSlice_zeroBlock, heq, ↓reduceIte]
          apply h2 j
          intro hmem
          rcases List.mem_cons.mp hmem with rfl | hr
          · exact heq rfl
          · exact hj hr
    by_cases hc : ∀ j : Fin m, j ∉ j₀ :: rest → blockSlice M j = Monomial.zero b
    · have hc' : ∀ j : Fin m, j ∉ rest → blockSlice (zeroBlock j₀ M) j = Monomial.zero b :=
        hcond_iff.mpr hc
      split
      · rw [List.map_cons, rat_prod_cons_local]
        congr 1
        apply rat_prod_map_congr_local
        intro j hj
        have hne : j ≠ j₀ := fun heq => hj0_not (heq ▸ hj)
        simp [hne]
      · exact absurd hc' ‹_›
    · have hc' : ¬ (∀ j : Fin m, j ∉ rest → blockSlice (zeroBlock j₀ M) j = Monomial.zero b) :=
        fun h1 => hc (hcond_iff.mp h1)
      split
      · exact absurd ‹_› hc'
      · exact Rat.mul_zero _

/-- **Disjoint Block Product Coefficient Formula**:
the coefficient of `M : Monomial (m * b)` in `∏_j liftBlockPoly j (f j)` is
`∏_j (f j).coeff (blockSlice M j)`. -/
theorem mvPolyFinProd_liftBlockPoly_coeff {m b : Nat} (f : Fin m → MvPoly b)
    (M : Monomial (m * b)) :
    (mvPolyFinProd (fun j => liftBlockPoly j (f j))).coeff M =
      finProd (fun j => (f j).coeff (blockSlice M j)) := by
  unfold mvPolyFinProd finProd
  rw [mvPolyFinProd_list_liftBlockPoly_coeff (List.finRange m) (List.nodup_finRange m) f M]
  split
  · rfl
  · rename_i hnot
    exfalso
    exact hnot (fun j hj => absurd (List.mem_finRange j) hj)

/-! ## Section 3: Variable-Partitioned Depth-4 Programs (`BlockSumOfProducts`) -/

/-- A variable-partitioned depth-4 (`ΣΠΣΠ`) arithmetic program with `k` additive terms,
`m` disjoint variable blocks, and `b` variables per block (`m * b` total variables). -/
structure BlockSumOfProducts (m b k : Nat) where
  factors : Fin k → Fin m → Semantics.Program b

/-- Operational evaluation of a `BlockSumOfProducts m b k` program at block-structured input `x`. -/
def evalBlockSOP {m b k : Nat} (F : BlockSumOfProducts m b k)
    (x : Fin m → Fin b → Rat) : Rat :=
  finSum (fun i => finProd (fun j => Semantics.eval (F.factors i j) (x j)))

/-- Canonical polynomial semantics of a `BlockSumOfProducts m b k` program in `MvPoly (m * b)`. -/
def toMvPolyBlockSOP {m b k : Nat} (F : BlockSumOfProducts m b k) : MvPoly (m * b) :=
  mvPolyFinSum (fun i => mvPolyFinProd (fun j => liftBlockPoly j (Semantics.toMvPoly (F.factors i j))))

/-- Exact semantic soundness: `evalBlockSOP F x = (toMvPolyBlockSOP F).eval (flattenPoint x)`. -/
theorem evalBlockSOP_eq_polynomial_eval {m b k : Nat} (F : BlockSumOfProducts m b k)
    (x : Fin m → Fin b → Rat) :
    evalBlockSOP F x = (toMvPolyBlockSOP F).eval (flattenPoint x) := by
  unfold evalBlockSOP toMvPolyBlockSOP
  rw [mvPolyFinSum_eval]
  apply finSum_congr
  intro i
  rw [mvPolyFinProd_eval]
  apply finProd_congr
  intro j
  rw [liftBlockPoly_eval_flatten, Semantics.eval_eq_polynomial_eval]

/-- Exact coefficient formula for `toMvPolyBlockSOP F`. -/
theorem toMvPolyBlockSOP_coeff {m b k : Nat} (F : BlockSumOfProducts m b k)
    (M : Monomial (m * b)) :
    (toMvPolyBlockSOP F).coeff M =
      finSum (fun i => finProd (fun j => (Semantics.toMvPoly (F.factors i j)).coeff (blockSlice M j))) := by
  unfold toMvPolyBlockSOP
  rw [mvPolyFinSum_coeff]
  apply finSum_congr
  intro i
  exact mvPolyFinProd_liftBlockPoly_coeff (fun j => Semantics.toMvPoly (F.factors i j)) M

/-- A `BlockSumOfProducts` vanishes everywhere iff its canonical polynomial is `0`. -/
theorem evalBlockSOP_eq_zero_all_iff {m b k : Nat} (F : BlockSumOfProducts m b k) :
    (∀ x : Fin m → Fin b → Rat, evalBlockSOP F x = 0) ↔ toMvPolyBlockSOP F = 0 := by
  constructor
  · intro hall
    apply Semantics.mvPoly_eq_zero_of_eval_eq_zero_all
    intro y
    rw [← flattenPoint_unflattenPoint y, ← evalBlockSOP_eq_polynomial_eval]
    exact hall (unflattenPoint y)
  · intro hzero x
    rw [evalBlockSOP_eq_polynomial_eval, hzero, MvPoly.eval_zero]

/-! ## Section 4: T19a — Structure-Preserving Simultaneous Block Substitution -/

/-- Blockwise Kronecker substitution curve point:
for each block `j : Fin m` and coordinate `r : Fin b`, `(t j) ^ weight d p r`. (T19a) -/
def blockSubstPoint (m b d p : Nat) (t : Fin m → Rat) : Fin m → Fin b → Rat :=
  fun j r => (t j) ^ Algebra.weight d p r

/-- Blockwise substituted univariate factor matrix `G(i, j) = substPoly d p (toMvPoly (F.factors i j))`. (T19a) -/
def blockSubstFactors {m b k : Nat} (d p : Nat) (F : BlockSumOfProducts m b k) :
    Fin k → Fin m → UniPoly :=
  fun i j => Algebra.substPoly d p (Semantics.toMvPoly (F.factors i j))

/-- **Evaluation Correspondence for Blockwise Substitution (T19a)**:
evaluating the `m`-variate `sumProdMvPoly` at `t` equals evaluating `F` at `blockSubstPoint m b d p t`. -/
theorem eval_sumProdMvPoly_blockSubst {m b k : Nat} (d p : Nat)
    (F : BlockSumOfProducts m b k) (t : Fin m → Rat) :
    (sumProdMvPoly (blockSubstFactors d p F)).eval t =
      evalBlockSOP F (blockSubstPoint m b d p t) := by
  rw [sumProdMvPoly_eval]
  unfold evalBlockSOP blockSubstFactors blockSubstPoint
  apply finSum_congr
  intro i
  apply finProd_congr
  intro j
  rw [Algebra.eval_substPoly, Semantics.eval_eq_polynomial_eval]
  rfl

/-- If no monomial `β ∈ f.support \ {α₀}` collides with `α₀` modulo `p` under Kronecker encoding,
then `(substPoly d p f).coeff (substExp d p α₀) = f.coeff α₀` (whether or not `α₀ ∈ f.support`). -/
private theorem coeff_substPoly_of_no_collision_at {b : Nat} (d p : Nat) (f : MvPoly b)
    (α₀ : Monomial b)
    (hnc : ∀ β ∈ f.support, β ≠ α₀ →
      Algebra.kroneckerEncode b d β.get % p ≠ Algebra.kroneckerEncode b d α₀.get % p) :
    (Algebra.substPoly d p f).coeff (Algebra.substExp d p α₀) = f.coeff α₀ := by
  unfold Algebra.substPoly
  rw [UniPoly.coeff_ofTerms, List.map_map, MvPoly.coeff, lookup_eq_sum_ite_mv f.sorted]
  apply rat_sum_map_congr
  intro q hq
  rcases q with ⟨β, c⟩
  simp only [Function.comp_apply]
  by_cases hβ : β = α₀
  · subst hβ
    simp
  · have hβ_sup : β ∈ f.support := List.mem_map.mpr ⟨(β, c), hq, rfl⟩
    have hexp_ne : Algebra.substExp d p β ≠ Algebra.substExp d p α₀ := by
      intro heq
      apply hnc β hβ_sup hβ
      rw [← Algebra.substExp_mod_eq d p β, ← Algebra.substExp_mod_eq d p α₀, heq]
    simp only [hβ, hexp_ne, ↓reduceIte]

private theorem exists_fin_ne_zero_of_finSum_ne_zero {k : Nat} (f : Fin k → Rat)
    (h : finSum f ≠ 0) : ∃ i : Fin k, f i ≠ 0 := by
  apply Decidable.byContradiction
  intro hnot
  apply h
  unfold finSum
  apply rat_sum_map_eq_zero
  intro i _
  apply Decidable.byContradiction
  intro hne
  exact hnot ⟨i, hne⟩

private theorem forall_fin_ne_zero_of_finProd_ne_zero {m : Nat} (f : Fin m → Rat)
    (h : finProd f ≠ 0) : ∀ j : Fin m, f j ≠ 0 := by
  intro j h0
  apply h
  have hmem : (0 : Rat) ∈ (List.finRange m).map f :=
    List.mem_map.mpr ⟨j, List.mem_finRange j, h0⟩
  have hprod_zero : ∀ l : List Rat, (0 : Rat) ∈ l → l.prod = 0 := by
    intro l hl
    induction l with
    | nil => cases hl
    | cons a rest ih =>
      rw [rat_prod_cons_local]
      rcases List.mem_cons.mp hl with rfl | hl'
      · exact Rat.zero_mul _
      · rw [ih hl', Rat.mul_zero]
  exact hprod_zero _ hmem

/-- **T19a (Collision-Free Block Substitution Non-Zero Preservation)**:
if `p` simultaneously separates `⋃_{i : Fin k} supp(F.factors i j)` for every block `j : Fin m`,
and `toMvPolyBlockSOP F ≠ 0`, then `sumProdMvPoly (blockSubstFactors d p F) ≠ 0` —
preserving non-zeroness even under arbitrary cancellation among the `k` additive terms. -/
theorem blockSubst_ne_zero_of_collision_free {m b d k : Nat} (p : Nat)
    (F : BlockSumOfProducts m b k)
    (hne : toMvPolyBlockSOP F ≠ 0)
    (hcf : ∀ j : Fin m,
      ∀ i₁ : Fin k, ∀ α₁ ∈ (Semantics.toMvPoly (F.factors i₁ j)).support,
      ∀ i₂ : Fin k, ∀ α₂ ∈ (Semantics.toMvPoly (F.factors i₂ j)).support,
      α₁ ≠ α₂ →
        Algebra.kroneckerEncode b d α₁.get % p ≠ Algebra.kroneckerEncode b d α₂.get % p) :
    sumProdMvPoly (blockSubstFactors d p F) ≠ 0 := by
  -- Extract a witness monomial `M₀` with `(toMvPolyBlockSOP F).coeff M₀ ≠ 0`
  have hterms_ne : (toMvPolyBlockSOP F).terms ≠ [] := by
    intro hnil
    exact hne ((MvPoly.sparsity_eq_zero_iff _).mp (by simp [MvPoly.sparsity, hnil]))
  cases hterms : (toMvPolyBlockSOP F).terms with
  | nil => exact absurd hterms hterms_ne
  | cons hd tl =>
    rcases hd with ⟨M₀, c₀⟩
    have hM₀_sup : M₀ ∈ (toMvPolyBlockSOP F).support :=
      List.mem_map.mpr ⟨(M₀, c₀), by rw [hterms]; exact List.mem_cons_self .., rfl⟩
    have hM₀_ne : (toMvPolyBlockSOP F).coeff M₀ ≠ 0 :=
      (MvPoly.mem_support_iff (toMvPolyBlockSOP F) M₀).mp hM₀_sup
    -- Since `(toMvPolyBlockSOP F).coeff M₀ ≠ 0`, some term `i*` contributes a nonzero product,
    -- which certifies that `blockSlice M₀ j ∈ supp(F.factors i* j)` for EVERY block `j`.
    rw [toMvPolyBlockSOP_coeff] at hM₀_ne
    rcases exists_fin_ne_zero_of_finSum_ne_zero _ hM₀_ne with ⟨iStar, hiStar⟩
    have hslice_sup : ∀ j : Fin m,
        blockSlice M₀ j ∈ (Semantics.toMvPoly (F.factors iStar j)).support := by
      intro j
      exact (MvPoly.mem_support_iff _ _).mpr
        (forall_fin_ne_zero_of_finProd_ne_zero _ hiStar j)
    -- Map `M₀` blockwise to the `m`-variate exponent vector `E₀`
    let E₀ : Monomial m := Monomial.ofFn (fun j => Algebra.substExp d p (blockSlice M₀ j))
    have hcoeff_eq :
        (sumProdMvPoly (blockSubstFactors d p F)).coeff E₀ =
          finSum (fun i => finProd (fun j =>
            (Semantics.toMvPoly (F.factors i j)).coeff (blockSlice M₀ j))) := by
      rw [sumProdMvPoly_eq_weighted, sumProdMvPolyWeighted_coeff]
      apply finSum_congr
      intro i
      rw [Rat.one_mul]
      apply finProd_congr
      intro j
      simp only [E₀, Monomial.get_ofFn, blockSubstFactors]
      exact coeff_substPoly_of_no_collision_at d p (Semantics.toMvPoly (F.factors i j))
        (blockSlice M₀ j) (fun β hβ hne_β => hcf j i β hβ iStar (blockSlice M₀ j) (hslice_sup j) hne_β)
    intro hzero
    rw [hzero, MvPoly.coeff_zero] at hcoeff_eq
    exact hM₀_ne hcoeff_eq.symm

private theorem length_flatMap_le_mul_local {α β : Type} (l : List α) (f : α → List β) (B : Nat)
    (h : ∀ x ∈ l, (f x).length ≤ B) :
    (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

/-- **T19a (Universal Prime Existence for Structure-Preserving Block Substitution)**:
for any nonzero `F : BlockSumOfProducts m b k` whose factors are each `(d, s)`-bounded-sparse,
there exists a single prime `p ∈ Algebra.firstPrimes (Algebra.familyPrimeCount m b d (k * s))`
such that `sumProdMvPoly (blockSubstFactors d p F) ≠ 0`. -/
theorem exists_prime_blockSubst_ne_zero {m b d s k : Nat}
    (F : BlockSumOfProducts m b k)
    (hF : ∀ i j, Algebra.IsBoundedSparse (F.factors i j) d s)
    (hne : toMvPolyBlockSOP F ≠ 0) :
    ∃ p ∈ Algebra.firstPrimes (Algebra.familyPrimeCount m b d (k * s)),
      sumProdMvPoly (blockSubstFactors d p F) ≠ 0 := by
  let blockList (j : Fin m) : List (Fin b → Nat) :=
    (List.finRange k).flatMap (fun i =>
      (Semantics.toMvPoly (F.factors i j)).support.map Monomial.get)
  let As : List (List (Fin b → Nat)) := (List.finRange m).map blockList
  have hAs_len : As.length ≤ m := by simp [As]
  have hAs_card : ∀ A ∈ As, A.length ≤ k * s := by
    intro A hA
    rcases List.mem_map.mp hA with ⟨j, _, rfl⟩
    have hle := length_flatMap_le_mul_local (List.finRange k)
      (fun i => (Semantics.toMvPoly (F.factors i j)).support.map Monomial.get) s
      (fun i _ => by
        have hsp := (hF i j).2
        simpa [MvPoly.support, MvPoly.sparsity] using hsp)
    simpa [blockList, List.length_finRange] using hle
  have hAs_deg : ∀ A ∈ As, ∀ a ∈ A, ∀ r, a r ≤ d := by
    intro A hA a ha r
    rcases List.mem_map.mp hA with ⟨j, _, rfl⟩
    rcases List.mem_flatMap.mp ha with ⟨i, _, hi⟩
    rcases List.mem_map.mp hi with ⟨α, hα, rfl⟩
    exact (hF i j).1 α hα r
  rcases Algebra.exists_separating_prime_family m b d (k * s) As hAs_len hAs_card hAs_deg with
    ⟨p, hp_mem, hsep⟩
  refine ⟨p, hp_mem, blockSubst_ne_zero_of_collision_free p F hne ?_⟩
  intro j i₁ α₁ hα₁ i₂ α₂ hα₂ hne_α
  have hBj_mem : blockList j ∈ As := List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  have h1_mem : α₁.get ∈ blockList j :=
    List.mem_flatMap.mpr ⟨i₁, List.mem_finRange i₁, List.mem_map.mpr ⟨α₁, hα₁, rfl⟩⟩
  have h2_mem : α₂.get ∈ blockList j :=
    List.mem_flatMap.mpr ⟨i₂, List.mem_finRange i₂, List.mem_map.mpr ⟨α₂, hα₂, rfl⟩⟩
  apply hsep (blockList j) hBj_mem α₁.get h1_mem α₂.get h2_mem
  intro hget
  exact hne_α (Monomial.ext (fun r => congrFun hget r))

/-! ## Section 5: T19b — Structured Universal Hitting Set -/

/-- **Structured Universal Hitting Set for `BlockSumOfProducts m b k` (T19b / P5.4)**:
iterates over:
- `p ∈ Algebra.firstPrimes (Algebra.familyPrimeCount m b d (k * s))`
- `u ∈ HittingSet.posNatPoints (k * m * (s - 1) + 1)`
- `t ∈ hammingBall m (k - 1) u (HittingSet.posNatPoints (k * s))`
and emits `blockSubstPoint m b d p t`. -/
def structuredHittingSet (m b d s k : Nat) : List (Fin m → Fin b → Rat) :=
  (Algebra.firstPrimes (Algebra.familyPrimeCount m b d (k * s))).flatMap fun p =>
    (HittingSet.posNatPoints (k * m * (s - 1) + 1)).flatMap fun u =>
      (hammingBall m (k - 1) u (HittingSet.posNatPoints (k * s))).map fun t =>
        blockSubstPoint m b d p t

/-- **T19b (Structured Hitting Set Completeness)**:
any variable-partitioned depth-4 program `F : BlockSumOfProducts m b k` whose factors are
each `(d, s)`-bounded-sparse vanishes identically iff it vanishes on `structuredHittingSet m b d s k`. -/
theorem structuredHittingSet_complete {m b d s k : Nat}
    (F : BlockSumOfProducts m b k)
    (hF : ∀ i j, Algebra.IsBoundedSparse (F.factors i j) d s) :
    (∀ x, evalBlockSOP F x = 0) ↔
      ∀ x ∈ structuredHittingSet m b d s k, evalBlockSOP F x = 0 := by
  constructor
  · intro hall x _
    exact hall x
  · intro hzero
    rw [evalBlockSOP_eq_zero_all_iff]
    apply Decidable.byContradiction
    intro hne
    rcases exists_prime_blockSubst_ne_zero F hF hne with ⟨p, hp_mem, hsub_ne⟩
    have hsp : ∀ i j, (blockSubstFactors d p F i j).sparsity ≤ s := fun i j =>
      Nat.le_trans (Algebra.substPoly_sparsity_le d p (Semantics.toMvPoly (F.factors i j))) (hF i j).2
    have hsub_zero : sumProdMvPoly (blockSubstFactors d p F) = 0 := by
      apply sumProdMvPoly_eq_zero_of_hammingBall_all_u (blockSubstFactors d p F) hsp
      intro u hu t ht
      rw [eval_sumProdMvPoly_blockSubst]
      apply hzero (blockSubstPoint m b d p t)
      unfold structuredHittingSet
      exact List.mem_flatMap.mpr ⟨p, hp_mem,
        List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨t, ht, rfl⟩⟩⟩
    exact hsub_ne hsub_zero

/-! ## Section 6: T19c — Complexity, Magnitude, and Bit-Length Bounds -/

/-- **T19c (Cardinality Bound)**:
the size of `structuredHittingSet m b d s k` is polynomial in `m, b, s, bitWidth d` for
every constant `k`, completely avoiding `s^m` exponential blowup. -/
theorem structuredHittingSet_length_le (m b d s k : Nat) :
    (structuredHittingSet m b d s k).length ≤
      Algebra.familyPrimeCount m b d (k * s) *
        (k * m * (s - 1) + 1) *
        (m * (k * s) + 1) ^ (k - 1) := by
  unfold structuredHittingSet
  have h1 :
      ((Algebra.firstPrimes (Algebra.familyPrimeCount m b d (k * s))).flatMap fun p =>
        (HittingSet.posNatPoints (k * m * (s - 1) + 1)).flatMap fun u =>
          (hammingBall m (k - 1) u (HittingSet.posNatPoints (k * s))).map fun t =>
            blockSubstPoint m b d p t).length ≤
      (Algebra.firstPrimes (Algebra.familyPrimeCount m b d (k * s))).length *
        ((k * m * (s - 1) + 1) * (m * (k * s) + 1) ^ (k - 1)) := by
    apply length_flatMap_le_mul_local
    intro p _
    have h2 :
        ((HittingSet.posNatPoints (k * m * (s - 1) + 1)).flatMap fun u =>
          (hammingBall m (k - 1) u (HittingSet.posNatPoints (k * s))).map fun t =>
            blockSubstPoint m b d p t).length ≤
        (HittingSet.posNatPoints (k * m * (s - 1) + 1)).length *
          (m * (k * s) + 1) ^ (k - 1) := by
      apply length_flatMap_le_mul_local
      intro u _
      rw [List.length_map]
      have hhb := hammingBall_length_le m (k - 1) u (HittingSet.posNatPoints (k * s))
      rwa [HittingSet.posNatPoints_length] at hhb
    rwa [HittingSet.posNatPoints_length] at h2
  rw [Algebra.firstPrimes_length, ← Nat.mul_assoc] at h1
  exact h1

/-- Maximum prime upper bound for `structuredHittingSet m b d s k` (from Chebyshev bound T05/T11B). -/
def structuredPrimeUpperBound (m b d s k : Nat) : Nat :=
  let K := Algebra.familyPrimeCount m b d (k * s)
  8 * K * (Algebra.bitWidth K + 1)

/-- Maximum univariate evaluation base `max (k * m * (s - 1) + 1) (k * s)`. -/
def structuredBaseUpperBound (m s k : Nat) : Nat :=
  max (k * m * (s - 1) + 1) (k * s)

private theorem rat_natCast_pow (a e : Nat) : ((a : Rat) ^ e) = ((a ^ e : Nat) : Rat) := by
  induction e with
  | zero => simp [Rat.pow_zero]
  | succ e ih =>
    rw [Rat.pow_succ, ih, Nat.pow_succ, Rat.natCast_mul]

private theorem le_of_two_pow_le_local {a b : Nat} (h : 2 ^ a ≤ 2 ^ b) : a ≤ b := by
  by_cases hlt : b < a
  · have h1 : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) hlt
    have h2 : 0 < 2 ^ b := Nat.pow_pos (by decide)
    rw [Nat.pow_succ] at h1
    omega
  · exact Nat.le_of_not_lt hlt

private theorem bitWidth_pow_le (a e : Nat) :
    Algebra.bitWidth (a ^ e) ≤ Algebra.bitWidth a * e + 1 := by
  by_cases h0 : a ^ e = 0
  · rw [h0, Algebra.bitWidth_zero]
    exact Nat.zero_le _
  · have hpos : 1 ≤ a ^ e := Nat.pos_of_ne_zero h0
    have hlt : 2 ^ (Algebra.bitWidth (a ^ e) - 1) < a ^ e + 1 :=
      Algebra.two_pow_bitWidth_sub_one_lt (a ^ e) hpos
    have ha_le : a ≤ 2 ^ Algebra.bitWidth a :=
      Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (Algebra.succ_le_two_pow_bitWidth a))
    have hpow_le : a ^ e ≤ 2 ^ (Algebra.bitWidth a * e) := by
      calc a ^ e ≤ (2 ^ Algebra.bitWidth a) ^ e := Nat.pow_le_pow_left ha_le e
        _ = 2 ^ (Algebra.bitWidth a * e) := (Nat.pow_mul 2 (Algebra.bitWidth a) e).symm
    have h2le : 2 ^ (Algebra.bitWidth (a ^ e) - 1) ≤ 2 ^ (Algebra.bitWidth a * e) := by omega
    have hsub : Algebra.bitWidth (a ^ e) - 1 ≤ Algebra.bitWidth a * e :=
      le_of_two_pow_le_local h2le
    omega

/-- **T19c (Coordinate Magnitude Bound)**:
every coordinate of every test point in `structuredHittingSet m b d s k` is a positive
natural number `v` bounded by `(structuredBaseUpperBound m s k) ^ (structuredPrimeUpperBound m b d s k - 1)`. -/
theorem structuredHittingSet_coord_bound (m b d s k : Nat)
    {x : Fin m → Fin b → Rat} (hx : x ∈ structuredHittingSet m b d s k)
    (j : Fin m) (r : Fin b) :
    ∃ v : Nat,
      x j r = (v : Rat) ∧
      1 ≤ v ∧
      v ≤ structuredBaseUpperBound m s k ^ (structuredPrimeUpperBound m b d s k - 1) := by
  unfold structuredHittingSet at hx
  rcases List.mem_flatMap.mp hx with ⟨p, hp_mem, hx1⟩
  rcases List.mem_flatMap.mp hx1 with ⟨u, hu_mem, hx2⟩
  rcases List.mem_map.mp hx2 with ⟨t, ht_mem, rfl⟩
  have hp_prime : Algebra.IsPrime p := Algebra.firstPrimes_all_prime _ p hp_mem
  have hp_bound : p ≤ structuredPrimeUpperBound m b d s k :=
    Algebra.firstPrimes_le_bound _ p hp_mem
  have hw_le : Algebra.weight d p r ≤ structuredPrimeUpperBound m b d s k - 1 := by
    have hmod : Algebra.weight d p r < p := Nat.mod_lt _ hp_prime.pos
    omega
  -- Extract natural number `a` with `1 ≤ a ≤ structuredBaseUpperBound m s k` and `t j = (a : Rat)`
  have ht_coord : t j ∈ u :: HittingSet.posNatPoints (k * s) :=
    (mem_hammingBall_iff.mp ht_mem).1 j
  have ha_ex : ∃ a : Nat, 1 ≤ a ∧ a ≤ structuredBaseUpperBound m s k ∧ t j = (a : Rat) := by
    rcases List.mem_cons.mp ht_coord with htu | htV
    · rcases List.mem_map.mp hu_mem with ⟨idx, hidx, rfl⟩
      have hlt : idx < k * m * (s - 1) + 1 := List.mem_range.mp hidx
      exact ⟨idx + 1, Nat.succ_pos idx,
        Nat.le_trans hlt (Nat.le_max_left _ _), htu⟩
    · rcases List.mem_map.mp htV with ⟨idx, hidx, hval⟩
      have hlt : idx < k * s := List.mem_range.mp hidx
      exact ⟨idx + 1, Nat.succ_pos idx,
        Nat.le_trans hlt (Nat.le_max_right _ _), hval.symm⟩
  rcases ha_ex with ⟨a, ha_pos, ha_le, hta⟩
  refine ⟨a ^ Algebra.weight d p r, ?_, Nat.pow_pos ha_pos, ?_⟩
  · unfold blockSubstPoint
    rw [hta, rat_natCast_pow]
  · have hM_pos : 1 ≤ structuredBaseUpperBound m s k := Nat.le_trans ha_pos ha_le
    exact Nat.le_trans
      (Nat.pow_le_pow_left ha_le (Algebra.weight d p r))
      (Nat.pow_le_pow_right hM_pos hw_le)

/-- **T19c (Coordinate Bit-Length Bound)**:
every coordinate of every test point in `structuredHittingSet m b d s k` is a positive
integer whose binary bit-length is bounded by
`(bitWidth (max (k * m * (s - 1) + 1) (k * s)) + 1) * (structuredPrimeUpperBound m b d s k - 1) + 1`,
which is polynomial in `m, b, k, s, bitWidth d` (logarithmic in `d`). -/
theorem structuredHittingSet_bitWidth_bound (m b d s k : Nat)
    {x : Fin m → Fin b → Rat} (hx : x ∈ structuredHittingSet m b d s k)
    (j : Fin m) (r : Fin b) :
    ∃ v : Nat,
      x j r = (v : Rat) ∧
      Algebra.bitWidth v ≤
        (Algebra.bitWidth (structuredBaseUpperBound m s k) + 1) *
          (structuredPrimeUpperBound m b d s k - 1) + 1 := by
  rcases structuredHittingSet_coord_bound m b d s k hx j r with ⟨v, hv_eq, _, hv_le⟩
  refine ⟨v, hv_eq, ?_⟩
  have h1 : Algebra.bitWidth v ≤
      Algebra.bitWidth (structuredBaseUpperBound m s k ^ (structuredPrimeUpperBound m b d s k - 1)) :=
    Algebra.bitWidth_mono hv_le
  have h2 := bitWidth_pow_le (structuredBaseUpperBound m s k) (structuredPrimeUpperBound m b d s k - 1)
  have h3 :
      Algebra.bitWidth (structuredBaseUpperBound m s k) * (structuredPrimeUpperBound m b d s k - 1) ≤
        (Algebra.bitWidth (structuredBaseUpperBound m s k) + 1) *
          (structuredPrimeUpperBound m b d s k - 1) :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  omega

/-! ## Section 7: T20 — Extended Equivalence Theorem for Variable-Partitioned Depth-4 Programs -/

/-- Negate a program AST via `0 - P`, preserving `(d, s)`-bounded-sparsity identically. -/
def negProgram {b : Nat} (P : Semantics.Program b) : Semantics.Program b :=
  Semantics.Program.sub (Semantics.Program.const 0) P

theorem eval_negProgram {b : Nat} (P : Semantics.Program b) (x : Fin b → Rat) :
    Semantics.eval (negProgram P) x = -(Semantics.eval P x) := by
  simp only [negProgram, Semantics.eval_sub, Semantics.eval_const]
  grind

theorem toMvPoly_negProgram {b : Nat} (P : Semantics.Program b) :
    Semantics.toMvPoly (negProgram P) = -(Semantics.toMvPoly P) := by
  apply MvPoly.ext
  intro α
  simp only [negProgram, Semantics.toMvPoly_sub, Semantics.toMvPoly_const, MvPoly.coeff_sub,
    MvPoly.coeff_neg, MvPoly.coeff_const]
  split <;> grind

theorem isBoundedSparse_negProgram {b d s : Nat} {P : Semantics.Program b}
    (hP : Algebra.IsBoundedSparse P d s) :
    Algebra.IsBoundedSparse (negProgram P) d s := by
  unfold Algebra.IsBoundedSparse MvPoly.IsBoundedSparse at hP ⊢
  rw [toMvPoly_negProgram]
  exact ⟨MvPoly.degBounded_neg hP.1, by rw [MvPoly.sparsity_neg]; exact hP.2⟩

/-- Difference `P - Q` of two variable-partitioned depth-4 programs (`m + 1` blocks),
formed by concatenating the `k₁` product terms of `P` with the `k₂` terms of `Q` whose
first factor (`j = 0`) is negated. Preserves `(d, s)`-bounded-sparsity of every factor. (T20) -/
def BlockSumOfProducts.sub {m b k₁ k₂ : Nat}
    (P : BlockSumOfProducts (m + 1) b k₁)
    (Q : BlockSumOfProducts (m + 1) b k₂) :
    BlockSumOfProducts (m + 1) b (k₁ + k₂) where
  factors := fun i j =>
    if h : i.val < k₁ then
      P.factors ⟨i.val, h⟩ j
    else
      let qFac := Q.factors ⟨i.val - k₁, by omega⟩ j
      if j.val = 0 then negProgram qFac else qFac

private theorem finSum_cast {n₁ n₂ : Nat} (h : n₁ = n₂) (f : Fin n₁ → Rat) :
    finSum f = finSum (fun i : Fin n₂ => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h
  rfl

private theorem finSum_add_split {k₁ k₂ : Nat} (f : Fin (k₁ + k₂) → Rat) :
    finSum f =
      finSum (fun i : Fin k₁ => f ⟨i.val, by omega⟩) +
      finSum (fun j : Fin k₂ => f ⟨k₁ + j.val, by omega⟩) := by
  induction k₁ with
  | zero =>
    rw [finSum_zero, Rat.zero_add, finSum_cast (Nat.zero_add k₂)]
    apply finSum_congr
    intro j
    congr 1
    apply Fin.ext
    simp
  | succ k₁ ih =>
    have hsucc : k₁ + 1 + k₂ = (k₁ + k₂) + 1 := by omega
    rw [finSum_cast hsucc, finSum_succ, finSum_succ, Rat.add_assoc]
    congr 1
    rw [ih (fun idx : Fin (k₁ + k₂) => f ⟨idx.succ.val, by omega⟩)]
    congr 1
    apply finSum_congr
    intro j
    congr 1
    apply Fin.ext
    simp only [Fin.val_succ]
    omega

theorem evalBlockSOP_sub {m b k₁ k₂ : Nat}
    (P : BlockSumOfProducts (m + 1) b k₁)
    (Q : BlockSumOfProducts (m + 1) b k₂)
    (x : Fin (m + 1) → Fin b → Rat) :
    evalBlockSOP (BlockSumOfProducts.sub P Q) x = evalBlockSOP P x - evalBlockSOP Q x := by
  unfold evalBlockSOP
  rw [finSum_add_split]
  have hleft :
      finSum (fun i : Fin k₁ =>
        finProd (fun j => Semantics.eval ((BlockSumOfProducts.sub P Q).factors ⟨i.val, by omega⟩ j) (x j))) =
      finSum (fun i : Fin k₁ => finProd (fun j => Semantics.eval (P.factors i j) (x j))) := by
    apply finSum_congr
    intro i
    apply finProd_congr
    intro j
    simp [BlockSumOfProducts.sub, i.isLt]
  have hright :
      finSum (fun i : Fin k₂ =>
        finProd (fun j => Semantics.eval ((BlockSumOfProducts.sub P Q).factors ⟨k₁ + i.val, by omega⟩ j) (x j))) =
      -(finSum (fun i : Fin k₂ => finProd (fun j => Semantics.eval (Q.factors i j) (x j)))) := by
    have hneg :
        finSum (fun i : Fin k₂ =>
          finProd (fun j => Semantics.eval ((BlockSumOfProducts.sub P Q).factors ⟨k₁ + i.val, by omega⟩ j) (x j))) =
        finSum (fun i : Fin k₂ => -(finProd (fun j => Semantics.eval (Q.factors i j) (x j)))) := by
      apply finSum_congr
      intro i
      rw [finProd_succ, finProd_succ]
      have hnotlt : ¬ (k₁ + i.val < k₁) := by omega
      have hsub : k₁ + i.val - k₁ = i.val := by omega
      have h0 :
          Semantics.eval ((BlockSumOfProducts.sub P Q).factors ⟨k₁ + i.val, by omega⟩ ⟨0, Nat.zero_lt_succ m⟩)
            (x ⟨0, Nat.zero_lt_succ m⟩) =
          -(Semantics.eval (Q.factors i ⟨0, Nat.zero_lt_succ m⟩) (x ⟨0, Nat.zero_lt_succ m⟩)) := by
        simp only [BlockSumOfProducts.sub, hnotlt, ↓reduceDIte, ↓reduceIte, eval_negProgram]
        have hi : (⟨k₁ + i.val - k₁, by omega⟩ : Fin k₂) = i := Fin.ext hsub
        rw [hi]
      have hrest :
          finProd (fun j : Fin m =>
            Semantics.eval ((BlockSumOfProducts.sub P Q).factors ⟨k₁ + i.val, by omega⟩ j.succ) (x j.succ)) =
          finProd (fun j : Fin m => Semantics.eval (Q.factors i j.succ) (x j.succ)) := by
        apply finProd_congr
        intro j
        have hjne : j.succ.val ≠ 0 := by simp
        simp only [BlockSumOfProducts.sub, hnotlt, ↓reduceDIte, hjne, ↓reduceIte]
        have hi : (⟨k₁ + i.val - k₁, by omega⟩ : Fin k₂) = i := Fin.ext hsub
        rw [hi]
      rw [h0, hrest, Rat.neg_mul]
    rw [hneg]
    unfold finSum
    exact rat_sum_map_neg (List.finRange k₂) _
  rw [hleft, hright, Rat.sub_eq_add_neg]

theorem isBoundedSparse_sub {m b d s k₁ k₂ : Nat}
    (P : BlockSumOfProducts (m + 1) b k₁)
    (Q : BlockSumOfProducts (m + 1) b k₂)
    (hP : ∀ i j, Algebra.IsBoundedSparse (P.factors i j) d s)
    (hQ : ∀ i j, Algebra.IsBoundedSparse (Q.factors i j) d s) :
    ∀ i j, Algebra.IsBoundedSparse ((BlockSumOfProducts.sub P Q).factors i j) d s := by
  intro i j
  simp only [BlockSumOfProducts.sub]
  split
  · exact hP _ j
  · split
    · exact isBoundedSparse_negProgram (hQ _ j)
    · exact hQ _ j

/-- **T20 (Extended Differential Testing Equivalence Theorem for Variable-Partitioned Depth-4 Programs)**:
two variable-partitioned depth-4 programs `P` (`k₁` terms) and `Q` (`k₂` terms) over `m` disjoint
blocks of `b` variables, whose factors are each `(d, s)`-bounded-sparse, are semantically equivalent
over all of `Rat^(m * b)` iff they agree on the finite structured hitting set
`structuredHittingSet m b d s (k₁ + k₂)`. -/
theorem block_differential_testing_complete {m b d s k₁ k₂ : Nat}
    (P : BlockSumOfProducts m b k₁) (Q : BlockSumOfProducts m b k₂)
    (hP : ∀ i j, Algebra.IsBoundedSparse (P.factors i j) d s)
    (hQ : ∀ i j, Algebra.IsBoundedSparse (Q.factors i j) d s) :
    (∀ x, evalBlockSOP P x = evalBlockSOP Q x) ↔
      ∀ x ∈ structuredHittingSet m b d s (k₁ + k₂), evalBlockSOP P x = evalBlockSOP Q x := by
  cases m with
  | zero =>
    -- When `m = 0`, `Fin 0 → Fin b → Rat` is a subsingleton, and `structuredHittingSet` is nonempty.
    constructor
    · intro hall x _; exact hall x
    · intro hhit x
      have hp_mem : ∃ p, p ∈ Algebra.firstPrimes (Algebra.familyPrimeCount 0 b d ((k₁ + k₂) * s)) := by
        have hlen : (Algebra.firstPrimes (Algebra.familyPrimeCount 0 b d ((k₁ + k₂) * s))).length ≥ 1 := by
          rw [Algebra.firstPrimes_length]
          unfold Algebra.familyPrimeCount
          omega
        cases hps : Algebra.firstPrimes (Algebra.familyPrimeCount 0 b d ((k₁ + k₂) * s)) with
        | nil => simp [hps] at hlen
        | cons p _ => exact ⟨p, List.mem_cons_self ..⟩
      rcases hp_mem with ⟨p, hp⟩
      have hu_mem : ((1 : Nat) : Rat) ∈ HittingSet.posNatPoints ((k₁ + k₂) * 0 * (s - 1) + 1) :=
        List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩
      let t0 : Fin 0 → Rat := fun j => Fin.elim0 j
      have ht_mem : t0 ∈ hammingBall 0 (k₁ + k₂ - 1) ((1 : Nat) : Rat)
          (HittingSet.posNatPoints ((k₁ + k₂) * s)) := by
        simp [hammingBall, t0]
      let x0 := blockSubstPoint 0 b d p t0
      have hx0_mem : x0 ∈ structuredHittingSet 0 b d s (k₁ + k₂) := by
        unfold structuredHittingSet
        exact List.mem_flatMap.mpr ⟨p, hp,
          List.mem_flatMap.mpr ⟨((1 : Nat) : Rat), hu_mem, List.mem_map.mpr ⟨t0, ht_mem, rfl⟩⟩⟩
      have hx_eq : x = x0 := by
        funext j
        exact Fin.elim0 j
      rw [hx_eq]
      exact hhit x0 hx0_mem
  | succ m' =>
    let D := BlockSumOfProducts.sub P Q
    have hD : ∀ i j, Algebra.IsBoundedSparse (D.factors i j) d s :=
      isBoundedSparse_sub P Q hP hQ
    have hcomplete := structuredHittingSet_complete D hD
    constructor
    · intro hall x _
      exact hall x
    · intro hhit x
      have hD_all : ∀ y, evalBlockSOP D y = 0 := by
        rw [hcomplete]
        intro y hy
        rw [evalBlockSOP_sub, hhit y hy]
        grind
      have hDx := hD_all x
      rw [evalBlockSOP_sub] at hDx
      grind

/-- **T20 Specialization (`k₁ = k₂ = 1`) — Equivalence of Two Factorized Programs**:
two variable-partitioned factorized programs `∏_{j=1}^m P_j(x^{(j)})` and `∏_{j=1}^m Q_j(x^{(j)})`
(such as E06 `∏_{j=1}^m (x_j + 1)`) with `(d, s)`-bounded-sparse factors are semantically equivalent
iff they agree on `structuredHittingSet m b d s 2` (polynomial size and polynomial bit-length). -/
theorem factorized_differential_testing_complete {m b d s : Nat}
    (P Q : Fin m → Semantics.Program b)
    (hP : ∀ j, Algebra.IsBoundedSparse (P j) d s)
    (hQ : ∀ j, Algebra.IsBoundedSparse (Q j) d s) :
    (∀ x : Fin m → Fin b → Rat,
        finProd (fun j => Semantics.eval (P j) (x j)) =
        finProd (fun j => Semantics.eval (Q j) (x j))) ↔
      ∀ x ∈ structuredHittingSet m b d s 2,
        finProd (fun j => Semantics.eval (P j) (x j)) =
        finProd (fun j => Semantics.eval (Q j) (x j)) := by
  let Pb : BlockSumOfProducts m b 1 := ⟨fun _ j => P j⟩
  let Qb : BlockSumOfProducts m b 1 := ⟨fun _ j => Q j⟩
  have hevalP : ∀ x, evalBlockSOP Pb x = finProd (fun j => Semantics.eval (P j) (x j)) := by
    intro x
    unfold evalBlockSOP
    rw [finSum_succ, finSum_zero, Rat.add_zero]
  have hevalQ : ∀ x, evalBlockSOP Qb x = finProd (fun j => Semantics.eval (Q j) (x j)) := by
    intro x
    unfold evalBlockSOP
    rw [finSum_succ, finSum_zero, Rat.add_zero]
  have hmain := block_differential_testing_complete (k₁ := 1) (k₂ := 1) Pb Qb
    (fun _ j => hP j) (fun _ j => hQ j)
  simpa [hevalP, hevalQ] using hmain

/-- Explicit polynomial cardinality bound for the `k = 2` factorized-program hitting set. (T19c / T20) -/
theorem structuredHittingSet_length_le_two (m b d s : Nat) :
    (structuredHittingSet m b d s 2).length ≤
      Algebra.familyPrimeCount m b d (2 * s) *
        (2 * m * (s - 1) + 1) *
        (m * (2 * s) + 1) := by
  simpa using structuredHittingSet_length_le m b d s 2

end VerifiedDifferentialTesting.OpenProblems
