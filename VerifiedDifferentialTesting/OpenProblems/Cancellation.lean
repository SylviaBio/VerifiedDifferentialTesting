import VerifiedDifferentialTesting.Algebra.PolyCore
import VerifiedDifferentialTesting.HittingSet.Univariate

/-!
# Block-Separated Sum-of-Products Cancellation and Hamming-Ball Elimination (Roadmap Task T18 / P5.2)

Formalizes the algebraic theory of sums of `k` products of univariate polynomials in `m`
disjoint variables `t_0, ..., t_{m-1}`:
  `F(t_0, ..., t_{m-1}) = ∑_{i : Fin k} ∏_{j : Fin m} G(i, j)(t_j)`

Provides:
1. Finite sum/product combinators (`finSum`, `finProd`, `uniFinSum`, `mvPolyFinSum`, `mvPolyFinProd`).
2. Disjoint coordinate lifting `liftUniToMv` and exact coefficient formula for products of
   disjoint univariate factors (`mvPolyFinProd_liftUniToMv_coeff`).
3. Canonical polynomial representations `sumProdMvPolyWeighted` and `sumProdMvPoly` with
   exact evaluation (`sumProdMvPoly_eval`) and coefficient characterizations.
4. Computable Hamming ball `hammingBall m r u V` around `(u, ..., u)` of radius `r`, with
   exact membership (`mem_hammingBall_iff`), monotonicity (`hammingBall_mono`), and
   polynomial cardinality bound (`hammingBall_length_le`: `≤ (m * V.length + 1) ^ r`).
5. **T18 Core Elimination Theorem (`sumProdMvPoly_eq_zero_of_hammingBall`)**:
   inductive row-elimination + Descartes positive-root hitting over Hamming balls of radius `k - 1`,
   plus the universal `u`-existence wrapper (`sumProdMvPoly_eq_zero_of_hammingBall_all_u`).
6. **T18 Structural Corollary for `k = 2` (`two_product_cancellation_proportional`)**:
   if two products of nonzero univariate factors in disjoint variables are equal, then
   corresponding factors are nonzero scalar multiples whose scalars multiply to `1`.

Zero external dependencies: pure Lean 4.36.0.
-/

namespace VerifiedDifferentialTesting.OpenProblems

open VerifiedDifferentialTesting.HittingSet

/-! ## Section 1: Finite Sums and Products over `Fin` -/

private theorem rat_prod_cons (a : Rat) (l : List Rat) :
    (a :: l).prod = a * l.prod := rfl

private theorem rat_prod_nil : ([] : List Rat).prod = 1 := rfl

private theorem rat_prod_map_one {α : Type} (l : List α) :
    (l.map (fun _ => (1 : Rat))).prod = 1 := by
  induction l with
  | nil => rfl
  | cons a rest ih => rw [List.map_cons, rat_prod_cons, ih, Rat.mul_one]

private theorem rat_prod_map_congr {α : Type} (l : List α) (f g : α → Rat)
    (h : ∀ x ∈ l, f x = g x) : (l.map f).prod = (l.map g).prod := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    rw [List.map_cons, List.map_cons, rat_prod_cons, rat_prod_cons,
      h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem rat_prod_map_mul {α : Type} (l : List α) (f g : α → Rat) :
    (l.map (fun x => f x * g x)).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp [Rat.mul_one]
  | cons a rest ih =>
    rw [List.map_cons, List.map_cons, List.map_cons,
      rat_prod_cons, rat_prod_cons, rat_prod_cons, ih]
    grind

private theorem rat_prod_map_ite_eq {α : Type} [DecidableEq α]
    (l : List α) (a : α) (v : Rat) (hnodup : l.Nodup) (hmem : a ∈ l) :
    (l.map (fun x => if x = a then v else (1 : Rat))).prod = v := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hxnot, hxs⟩
    rw [List.map_cons, rat_prod_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp only [↓reduceIte]
      have htail : (xs.map (fun y => if y = a then v else (1 : Rat))).prod = 1 := by
        calc (xs.map (fun y => if y = a then v else (1 : Rat))).prod
            = (xs.map (fun _ => (1 : Rat))).prod := by
              apply rat_prod_map_congr
              intro y hy
              have hne : y ≠ a := fun h => hxnot (h ▸ hy)
              simp [hne]
          _ = 1 := rat_prod_map_one xs
      rw [htail, Rat.mul_one]
    · have hxne : x ≠ a := fun h => hxnot (h ▸ hmem')
      simp only [hxne, ↓reduceIte, Rat.one_mul]
      exact ih hxs hmem'

private theorem rat_prod_map_ne_zero {α : Type} (l : List α) (f : α → Rat)
    (h : ∀ x ∈ l, f x ≠ 0) : (l.map f).prod ≠ 0 := by
  induction l with
  | nil =>
    rw [List.map_nil, rat_prod_nil]
    decide
  | cons a rest ih =>
    rw [List.map_cons, rat_prod_cons]
    intro h0
    rcases Rat.mul_eq_zero.mp h0 with ha | hrest
    · exact h a (List.mem_cons_self ..) ha
    · exact ih (fun x hx => h x (List.mem_cons_of_mem a hx)) hrest

private theorem rat_prod_map_extract {α : Type} [DecidableEq α]
    (l : List α) (f : α → Rat) (a : α) (hnodup : l.Nodup) (hmem : a ∈ l) :
    (l.map f).prod = f a * (l.map (fun x => if x = a then (1 : Rat) else f x)).prod := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hxnot, hxs⟩
    rw [List.map_cons, List.map_cons, rat_prod_cons, rat_prod_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp only [↓reduceIte, Rat.one_mul]
      congr 1
      apply rat_prod_map_congr
      intro y hy
      have hne : y ≠ a := fun h => hxnot (h ▸ hy)
      simp [hne]
    · have hxne : x ≠ a := fun h => hxnot (h ▸ hmem')
      simp only [hxne, ↓reduceIte]
      rw [ih hxs hmem']
      grind

/-- Finite sum over `Fin k` in `Rat`. -/
def finSum {k : Nat} (f : Fin k → Rat) : Rat :=
  ((List.finRange k).map f).sum

/-- Finite product over `Fin m` in `Rat`. -/
def finProd {m : Nat} (f : Fin m → Rat) : Rat :=
  ((List.finRange m).map f).prod

@[simp]
theorem finSum_zero (f : Fin 0 → Rat) : finSum f = 0 := rfl

theorem finSum_succ {k : Nat} (f : Fin (k + 1) → Rat) :
    finSum f = f ⟨0, Nat.zero_lt_succ k⟩ + finSum (fun i => f i.succ) := by
  unfold finSum
  rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
  rfl

theorem finSum_congr {k : Nat} (f g : Fin k → Rat) (h : ∀ i, f i = g i) :
    finSum f = finSum g :=
  rat_sum_map_congr (List.finRange k) f g (fun i _ => h i)

theorem finSum_add {k : Nat} (f g : Fin k → Rat) :
    finSum (fun i => f i + g i) = finSum f + finSum g :=
  rat_sum_map_add (List.finRange k) f g

theorem finSum_sub {k : Nat} (f g : Fin k → Rat) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  calc finSum (fun i => f i - g i)
      = finSum (fun i => f i + -(g i)) := finSum_congr _ _ (fun i => Rat.sub_eq_add_neg _ _)
    _ = finSum f + finSum (fun i => -(g i)) := finSum_add _ _
    _ = finSum f + -(finSum g) := by
        congr 1
        unfold finSum
        exact rat_sum_map_neg (List.finRange k) g
    _ = finSum f - finSum g := (Rat.sub_eq_add_neg _ _).symm

theorem finSum_mul_left {k : Nat} (c : Rat) (f : Fin k → Rat) :
    finSum (fun i => c * f i) = c * finSum f :=
  rat_sum_map_mul_left c (List.finRange k) f

theorem finSum_mul_right {k : Nat} (c : Rat) (f : Fin k → Rat) :
    finSum (fun i => f i * c) = finSum f * c :=
  rat_sum_map_mul_right c (List.finRange k) f

@[simp]
theorem finProd_zero (f : Fin 0 → Rat) : finProd f = 1 := rfl

theorem finProd_succ {m : Nat} (f : Fin (m + 1) → Rat) :
    finProd f = f ⟨0, Nat.zero_lt_succ m⟩ * finProd (fun j => f j.succ) := by
  unfold finProd
  rw [List.finRange_succ, List.map_cons, rat_prod_cons, List.map_map]
  rfl

theorem finProd_congr {m : Nat} (f g : Fin m → Rat) (h : ∀ j, f j = g j) :
    finProd f = finProd g :=
  rat_prod_map_congr (List.finRange m) f g (fun j _ => h j)

theorem finProd_mul {m : Nat} (f g : Fin m → Rat) :
    finProd (fun j => f j * g j) = finProd f * finProd g :=
  rat_prod_map_mul (List.finRange m) f g

theorem finProd_ne_zero {m : Nat} (f : Fin m → Rat) (h : ∀ j, f j ≠ 0) :
    finProd f ≠ 0 :=
  rat_prod_map_ne_zero (List.finRange m) f (fun j _ => h j)

theorem finProd_ite_eq {m : Nat} (j₀ : Fin m) (v : Rat) :
    finProd (fun j => if j = j₀ then v else (1 : Rat)) = v :=
  rat_prod_map_ite_eq (List.finRange m) j₀ v (List.nodup_finRange m) (List.mem_finRange j₀)

/-- Finite sum over `Fin k` in `UniPoly`. -/
def uniFinSum {k : Nat} (f : Fin k → UniPoly) : UniPoly :=
  (List.finRange k).foldr (fun i acc => f i + acc) 0

private theorem uniFinSum_list_coeff {α : Type} (l : List α) (f : α → UniPoly) (e : Nat) :
    (l.foldr (fun i acc => f i + acc) 0).coeff e = (l.map (fun i => (f i).coeff e)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldr_cons, UniPoly.coeff_add, List.map_cons, List.sum_cons, ih]

private theorem uniFinSum_list_eval {α : Type} (l : List α) (f : α → UniPoly) (t : Rat) :
    (l.foldr (fun i acc => f i + acc) 0).eval t = (l.map (fun i => (f i).eval t)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldr_cons, UniPoly.eval_add, List.map_cons, List.sum_cons, ih]

private theorem uniFinSum_list_sparsity_le {α : Type} (l : List α) (f : α → UniPoly) (s : Nat)
    (hsp : ∀ x ∈ l, (f x).sparsity ≤ s) :
    (l.foldr (fun i acc => f i + acc) 0).sparsity ≤ l.length * s := by
  induction l with
  | nil => simp [UniPoly.sparsity_zero]
  | cons a rest ih =>
    simp only [List.foldr_cons, List.length_cons, Nat.succ_mul]
    have h1 := UniPoly.sparsity_add_le (f a) (rest.foldr (fun i acc => f i + acc) 0)
    have h2 := hsp a (List.mem_cons_self ..)
    have h3 := ih (fun x hx => hsp x (List.mem_cons_of_mem a hx))
    omega

theorem uniFinSum_coeff {k : Nat} (f : Fin k → UniPoly) (e : Nat) :
    (uniFinSum f).coeff e = finSum (fun i => (f i).coeff e) :=
  uniFinSum_list_coeff (List.finRange k) f e

theorem uniFinSum_eval {k : Nat} (f : Fin k → UniPoly) (t : Rat) :
    (uniFinSum f).eval t = finSum (fun i => (f i).eval t) :=
  uniFinSum_list_eval (List.finRange k) f t

theorem uniFinSum_sparsity_le {k s : Nat} (f : Fin k → UniPoly)
    (hsp : ∀ i, (f i).sparsity ≤ s) :
    (uniFinSum f).sparsity ≤ k * s := by
  have h := uniFinSum_list_sparsity_le (List.finRange k) f s (fun i _ => hsp i)
  simpa [uniFinSum, List.length_finRange] using h

/-- Finite sum over `Fin k` in `MvPoly m`. -/
def mvPolyFinSum {k m : Nat} (f : Fin k → MvPoly m) : MvPoly m :=
  (List.finRange k).foldr (fun i acc => f i + acc) 0

/-- Finite product over `Fin r` in `MvPoly m`. -/
def mvPolyFinProd {r m : Nat} (f : Fin r → MvPoly m) : MvPoly m :=
  (List.finRange r).foldr (fun j acc => f j * acc) 1

private theorem mvPolyFinSum_list_coeff {α : Type} {m : Nat}
    (l : List α) (f : α → MvPoly m) (mon : Monomial m) :
    (l.foldr (fun i acc => f i + acc) 0).coeff mon = (l.map (fun i => (f i).coeff mon)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldr_cons, MvPoly.coeff_add, List.map_cons, List.sum_cons, ih]

private theorem mvPolyFinSum_list_eval {α : Type} {m : Nat}
    (l : List α) (f : α → MvPoly m) (t : Fin m → Rat) :
    (l.foldr (fun i acc => f i + acc) 0).eval t = (l.map (fun i => (f i).eval t)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldr_cons, MvPoly.eval_add, List.map_cons, List.sum_cons, ih]

private theorem mvPolyFinProd_list_eval {α : Type} {m : Nat}
    (l : List α) (f : α → MvPoly m) (t : Fin m → Rat) :
    (l.foldr (fun j acc => f j * acc) 1).eval t = (l.map (fun j => (f j).eval t)).prod := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldr_cons, MvPoly.eval_mul, List.map_cons, rat_prod_cons, ih]

@[simp]
theorem mvPolyFinSum_zero {m : Nat} (f : Fin 0 → MvPoly m) : mvPolyFinSum f = 0 := rfl

theorem mvPolyFinSum_coeff {k m : Nat} (f : Fin k → MvPoly m) (mon : Monomial m) :
    (mvPolyFinSum f).coeff mon = finSum (fun i => (f i).coeff mon) :=
  mvPolyFinSum_list_coeff (List.finRange k) f mon

theorem mvPolyFinSum_eval {k m : Nat} (f : Fin k → MvPoly m) (t : Fin m → Rat) :
    (mvPolyFinSum f).eval t = finSum (fun i => (f i).eval t) :=
  mvPolyFinSum_list_eval (List.finRange k) f t

@[simp]
theorem mvPolyFinProd_zero {m : Nat} (f : Fin 0 → MvPoly m) : mvPolyFinProd f = 1 := rfl

theorem mvPolyFinProd_eval {r m : Nat} (f : Fin r → MvPoly m) (t : Fin m → Rat) :
    (mvPolyFinProd f).eval t = finProd (fun j => (f j).eval t) :=
  mvPolyFinProd_list_eval (List.finRange r) f t

/-! ## Section 2: Lifting Univariate Polynomials to Disjoint Variables (`liftUniToMv`) -/

/-- Single-coordinate monomial `t_j ^ e` in `Monomial m`. -/
def monomialAt {m : Nat} (j : Fin m) (e : Nat) : Monomial m :=
  Monomial.ofFn (fun i => if i = j then e else 0)

@[simp]
theorem monomialAt_get {m : Nat} (j : Fin m) (e : Nat) (i : Fin m) :
    (monomialAt j e).get i = if i = j then e else 0 := by
  simp [monomialAt]

theorem monomialAt_eval {m : Nat} (j : Fin m) (e : Nat) (t : Fin m → Rat) :
    (monomialAt j e).eval t = (t j) ^ e := by
  unfold Monomial.eval
  calc ((List.finRange m).map (fun i => (t i) ^ ((monomialAt j e).get i))).prod
      = ((List.finRange m).map (fun i => if i = j then (t j) ^ e else (1 : Rat))).prod := by
        apply rat_prod_map_congr
        intro i _
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Rat.pow_zero]
    _ = (t j) ^ e := rat_prod_map_ite_eq (List.finRange m) j ((t j) ^ e)
        (List.nodup_finRange m) (List.mem_finRange j)

/-- Lift a univariate polynomial `g` into coordinate `j` of `MvPoly m` (`X ↦ t_j`). (T18) -/
def liftUniToMv {m : Nat} (j : Fin m) (g : UniPoly) : MvPoly m :=
  MvPoly.ofTerms (g.terms.map (fun (e, c) => (monomialAt j e, c)))

/-- Evaluation correspondence for `liftUniToMv`: `(liftUniToMv j g).eval t = g.eval (t j)`. (T18) -/
theorem liftUniToMv_eval {m : Nat} (j : Fin m) (g : UniPoly) (t : Fin m → Rat) :
    (liftUniToMv j g).eval t = g.eval (t j) := by
  unfold liftUniToMv
  rw [MvPoly.eval_ofTerms, UniPoly.eval_eq_sum, List.map_map]
  apply rat_sum_map_congr
  intro p _
  rcases p with ⟨e, c⟩
  simp only [Function.comp_apply, monomialAt_eval]

theorem liftUniToMv_zero {m : Nat} (j : Fin m) : liftUniToMv j 0 = 0 := rfl

private theorem lookup_eq_sum_ite_gen {K : Type} [SparseAssoc.KeyOrder K]
    {l : List (K × Rat)} (hs : SparseAssoc.Sorted l) (k : K) :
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
        have hne : q.1 ≠ k' := fun h => SparseAssoc.KeyOrder.lt_irrefl k' (h ▸ hlt)
        simp [hne]
      rw [htail, Rat.add_zero]
    · simp only [heq, ↓reduceIte, Rat.zero_add]
      exact ih hs.2

private theorem liftUniToMv_coeff_of_zeros {m : Nat} (j : Fin m) (g : UniPoly) (α : Monomial m)
    (hzeros : ∀ i : Fin m, i ≠ j → α.get i = 0) :
    (liftUniToMv j g).coeff α = g.coeff (α.get j) := by
  unfold liftUniToMv
  rw [MvPoly.coeff_ofTerms, List.map_map, UniPoly.coeff, lookup_eq_sum_ite_gen g.sorted]
  apply rat_sum_map_congr
  intro p _
  rcases p with ⟨e, c⟩
  simp only [Function.comp_apply]
  have hiff : monomialAt j e = α ↔ e = α.get j := by
    constructor
    · intro h
      have hj := congrArg (fun mon => mon.get j) h
      simpa using hj
    · intro h
      apply Monomial.ext
      intro i
      by_cases hij : i = j
      · subst hij; simp [h]
      · simp [hij, hzeros i hij]
  by_cases he : e = α.get j
  · subst he
    have hm : monomialAt j (α.get j) = α := hiff.mpr rfl
    simp only [hm, ↓reduceIte]
  · have hm : monomialAt j e ≠ α := fun h => he (hiff.mp h)
    simp only [he, hm, ↓reduceIte]

private theorem liftUniToMv_coeff_eq_zero_of_ne {m : Nat} (j : Fin m) (g : UniPoly)
    (α : Monomial m) {i : Fin m} (hne : i ≠ j) (hi : α.get i ≠ 0) :
    (liftUniToMv j g).coeff α = 0 := by
  unfold liftUniToMv
  rw [MvPoly.coeff_ofTerms, List.map_map]
  apply rat_sum_map_eq_zero
  intro p _
  rcases p with ⟨e, c⟩
  simp only [Function.comp_apply]
  have hne_m : monomialAt j e ≠ α := by
    intro h
    have hgi := congrArg (fun mon => mon.get i) h
    simp [hne] at hgi
    exact hi hgi.symm
  simp [hne_m]

private theorem liftUniToMv_support_zero_other {m : Nat} (j : Fin m) (g : UniPoly)
    {α : Monomial m} (hα : α ∈ (liftUniToMv j g).support) :
    ∀ i : Fin m, i ≠ j → α.get i = 0 := by
  intro i hij
  apply Decidable.byContradiction
  intro hi
  have h0 := liftUniToMv_coeff_eq_zero_of_ne j g α hij hi
  exact ((MvPoly.mem_support_iff (liftUniToMv j g) α).mp hα) h0

/-- Replace coordinate `j₀` of monomial `α` with `0`. -/
private def zeroCoord {m : Nat} (j₀ : Fin m) (α : Monomial m) : Monomial m :=
  Monomial.ofFn (fun i => if i = j₀ then 0 else α.get i)

@[simp]
private theorem zeroCoord_get {m : Nat} (j₀ : Fin m) (α : Monomial m) (i : Fin m) :
    (zeroCoord j₀ α).get i = if i = j₀ then 0 else α.get i := by
  simp [zeroCoord]

private theorem coeff_mul_liftUniToMv {m : Nat} (j₀ : Fin m) (g₀ : UniPoly) (h : MvPoly m)
    (hh : ∀ B ∈ h.support, B.get j₀ = 0) (α : Monomial m) :
    (liftUniToMv j₀ g₀ * h).coeff α = g₀.coeff (α.get j₀) * h.coeff (zeroCoord j₀ α) := by
  let p := liftUniToMv j₀ g₀
  change SparseAssoc.lookup (SparseAssoc.mulList p.terms h.terms) α = _
  rw [SparseAssoc.lookup_mulList p.terms h.sorted α]
  have hinner :
      (p.terms.map (fun q =>
        (h.terms.map (fun r => if q.1.add r.1 = α then q.2 * r.2 else 0)).sum)).sum =
      (p.terms.map (fun q =>
        (if q.1 = monomialAt j₀ (α.get j₀) then q.2 else 0) *
          (h.terms.map (fun r => if r.1 = zeroCoord j₀ α then r.2 else 0)).sum)).sum := by
    apply rat_sum_map_congr
    intro q hq
    have hq_sup : q.1 ∈ p.support := List.mem_map.mpr ⟨q, hq, rfl⟩
    have hq_other : ∀ i, i ≠ j₀ → q.1.get i = 0 := liftUniToMv_support_zero_other j₀ g₀ hq_sup
    rw [← rat_sum_map_mul_left]
    apply rat_sum_map_congr
    intro r hr
    have hr_sup : r.1 ∈ h.support := List.mem_map.mpr ⟨r, hr, rfl⟩
    have hr_j0 : r.1.get j₀ = 0 := hh r.1 hr_sup
    have hiff : q.1.add r.1 = α ↔ q.1 = monomialAt j₀ (α.get j₀) ∧ r.1 = zeroCoord j₀ α := by
      constructor
      · intro hadd
        constructor
        · apply Monomial.ext
          intro i
          by_cases hij : i = j₀
          · subst hij
            have hgi := congrArg (fun mon => mon.get i) hadd
            simp [hr_j0] at hgi
            simp [hgi]
          · simp [hij, hq_other i hij]
        · apply Monomial.ext
          intro i
          by_cases hij : i = j₀
          · subst hij; simp [hr_j0]
          · have hgi := congrArg (fun mon => mon.get i) hadd
            simp [hq_other i hij] at hgi
            simp [hij, hgi]
      · rintro ⟨hqeq, hreq⟩
        apply Monomial.ext
        intro i
        rw [hqeq, hreq]
        by_cases hij : i = j₀
        · subst hij; simp
        · simp [hij]
    by_cases h1 : q.1 = monomialAt j₀ (α.get j₀)
    · by_cases h2 : r.1 = zeroCoord j₀ α
      · have hadd : q.1.add r.1 = α := hiff.mpr ⟨h1, h2⟩
        simp only [hadd, ↓reduceIte]
        simp only [h1, h2, ↓reduceIte]
      · have hadd : q.1.add r.1 ≠ α := fun ha => h2 (hiff.mp ha).2
        simp only [hadd, ↓reduceIte]
        simp only [h1, h2, ↓reduceIte, Rat.mul_zero]
    · have hadd : q.1.add r.1 ≠ α := fun ha => h1 (hiff.mp ha).1
      simp only [hadd, ↓reduceIte]
      simp only [h1, ↓reduceIte, Rat.zero_mul]
  change (p.terms.map (fun q =>
    (h.terms.map (fun r => if q.1.add r.1 = α then q.2 * r.2 else 0)).sum)).sum = _
  rw [hinner, rat_sum_map_mul_right]
  have hp_coeff :
      (p.terms.map (fun q => if q.1 = monomialAt j₀ (α.get j₀) then q.2 else 0)).sum =
        p.coeff (monomialAt j₀ (α.get j₀)) :=
    (lookup_eq_sum_ite_gen p.sorted (monomialAt j₀ (α.get j₀))).symm
  have hh_coeff :
      (h.terms.map (fun r => if r.1 = zeroCoord j₀ α then r.2 else 0)).sum =
        h.coeff (zeroCoord j₀ α) :=
    (lookup_eq_sum_ite_gen h.sorted (zeroCoord j₀ α)).symm
  rw [hp_coeff, hh_coeff]
  have hp_eq : p.coeff (monomialAt j₀ (α.get j₀)) = g₀.coeff (α.get j₀) := by
    have h0 := liftUniToMv_coeff_of_zeros j₀ g₀ (monomialAt j₀ (α.get j₀))
      (fun i hij => by simp [hij])
    simpa [p] using h0
  rw [hp_eq]

private theorem mvPolyFinProd_list_liftUniToMv_coeff {m : Nat}
    (js : List (Fin m)) (hnd : js.Nodup) (g : Fin m → UniPoly) (α : Monomial m) :
    (js.foldr (fun j acc => liftUniToMv j (g j) * acc) 1).coeff α =
      if ∀ j : Fin m, j ∉ js → α.get j = 0 then
        (js.map (fun j => (g j).coeff (α.get j))).prod
      else 0 := by
  induction js generalizing α with
  | nil =>
    simp only [List.foldr_nil, MvPoly.coeff_one, List.not_mem_nil, not_false_eq_true,
      forall_const, List.map_nil, rat_prod_nil]
    have hiff : Monomial.zero m = α ↔ ∀ j : Fin m, α.get j = 0 := by
      constructor
      · rintro rfl j; simp
      · intro h; apply Monomial.ext; intro j; simp [h j]
    by_cases h : ∀ j : Fin m, α.get j = 0
    · have hz : Monomial.zero m = α := hiff.mpr h
      simp [h, hz]
    · have hz : Monomial.zero m ≠ α := fun heq => h (hiff.mp heq)
      simp [h, hz]
  | cons j₀ rest ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hj0_not, hrest_nd⟩
    simp only [List.foldr_cons]
    let h := rest.foldr (fun j acc => liftUniToMv j (g j) * acc) 1
    have hh : ∀ B ∈ h.support, B.get j₀ = 0 := by
      intro B hB
      have hB_nz : h.coeff B ≠ 0 := (MvPoly.mem_support_iff h B).mp hB
      have hihB := ih hrest_nd B
      change h.coeff B = _ at hihB
      rw [hihB] at hB_nz
      split at hB_nz
      · rename_i hcond
        exact hcond j₀ hj0_not
      · exact absurd rfl hB_nz
    rw [coeff_mul_liftUniToMv j₀ (g j₀) h hh α]
    have hih_zero := ih hrest_nd (zeroCoord j₀ α)
    change h.coeff (zeroCoord j₀ α) = _ at hih_zero
    rw [hih_zero]
    have hcond_iff :
        (∀ j : Fin m, j ∉ rest → (zeroCoord j₀ α).get j = 0) ↔
          (∀ j : Fin m, j ∉ j₀ :: rest → α.get j = 0) := by
      constructor
      · intro h1 j hj
        have hne : j ≠ j₀ := fun heq => hj (heq ▸ List.mem_cons_self ..)
        have hnotr : j ∉ rest := fun hr => hj (List.mem_cons_of_mem j₀ hr)
        have hget := h1 j hnotr
        simpa [hne] using hget
      · intro h2 j hj
        by_cases heq : j = j₀
        · subst heq; simp
        · simp only [zeroCoord_get, heq, ↓reduceIte]
          apply h2 j
          intro hmem
          rcases List.mem_cons.mp hmem with rfl | hr
          · exact heq rfl
          · exact hj hr
    by_cases hc : ∀ j : Fin m, j ∉ j₀ :: rest → α.get j = 0
    · have hc' : ∀ j : Fin m, j ∉ rest → (zeroCoord j₀ α).get j = 0 := hcond_iff.mpr hc
      split
      · rw [List.map_cons, rat_prod_cons]
        congr 1
        apply rat_prod_map_congr
        intro j hj
        have hne : j ≠ j₀ := fun heq => hj0_not (heq ▸ hj)
        simp [hne]
      · exact absurd hc' ‹_›
    · have hc' : ¬ (∀ j : Fin m, j ∉ rest → (zeroCoord j₀ α).get j = 0) :=
        fun h1 => hc (hcond_iff.mp h1)
      split
      · exact absurd ‹_› hc'
      · exact Rat.mul_zero _

/-- **Disjoint Univariate Product Coefficient Formula (T18)**:
the coefficient of monomial `α` in `∏_j g_j(t_j)` is `∏_j (g_j).coeff (α.get j)`. -/
theorem mvPolyFinProd_liftUniToMv_coeff {m : Nat} (g : Fin m → UniPoly) (α : Monomial m) :
    (mvPolyFinProd (fun j => liftUniToMv j (g j))).coeff α =
      finProd (fun j => (g j).coeff (α.get j)) := by
  unfold mvPolyFinProd finProd
  rw [mvPolyFinProd_list_liftUniToMv_coeff (List.finRange m) (List.nodup_finRange m) g α]
  split
  · rfl
  · rename_i hnot
    exfalso
    exact hnot (fun j hj => absurd (List.mem_finRange j) hj)

/-! ## Section 3: Weighted and Unweighted Sum-of-Products Polynomials -/

/-- Weighted sum of `k` products of univariate polynomials in `m` disjoint variables:
`∑_{i : Fin k} w i * ∏_{j : Fin m} G(i, j)(t_j)`. (T18) -/
def sumProdMvPolyWeighted {k m : Nat} (w : Fin k → Rat) (G : Fin k → Fin m → UniPoly) : MvPoly m :=
  mvPolyFinSum (fun i => MvPoly.scale (w i) (mvPolyFinProd (fun j => liftUniToMv j (G i j))))

/-- Sum of `k` products of univariate polynomials in `m` disjoint variables:
`∑_{i : Fin k} ∏_{j : Fin m} G(i, j)(t_j)`. (T18) -/
def sumProdMvPoly {k m : Nat} (G : Fin k → Fin m → UniPoly) : MvPoly m :=
  mvPolyFinSum (fun i => mvPolyFinProd (fun j => liftUniToMv j (G i j)))

private theorem mvPoly_scale_one {m : Nat} (f : MvPoly m) : MvPoly.scale 1 f = f := by
  apply MvPoly.ext
  intro α
  rw [MvPoly.coeff_scale, Rat.one_mul]

theorem sumProdMvPoly_eq_weighted {k m : Nat} (G : Fin k → Fin m → UniPoly) :
    sumProdMvPoly G = sumProdMvPolyWeighted (fun _ => 1) G := by
  unfold sumProdMvPoly sumProdMvPolyWeighted
  congr 1
  funext i
  exact (mvPoly_scale_one _).symm

theorem sumProdMvPolyWeighted_zero_k {m : Nat} (w : Fin 0 → Rat) (G : Fin 0 → Fin m → UniPoly) :
    sumProdMvPolyWeighted w G = 0 := rfl

theorem sumProdMvPolyWeighted_eval {k m : Nat} (w : Fin k → Rat)
    (G : Fin k → Fin m → UniPoly) (t : Fin m → Rat) :
    (sumProdMvPolyWeighted w G).eval t =
      finSum (fun i => w i * finProd (fun j => (G i j).eval (t j))) := by
  unfold sumProdMvPolyWeighted
  rw [mvPolyFinSum_eval]
  apply finSum_congr
  intro i
  rw [MvPoly.eval_scale, mvPolyFinProd_eval]
  congr 1
  apply finProd_congr
  intro j
  exact liftUniToMv_eval j (G i j) t

/-- Exact evaluation formula for `sumProdMvPoly`. (T18) -/
theorem sumProdMvPoly_eval {k m : Nat} (G : Fin k → Fin m → UniPoly) (t : Fin m → Rat) :
    (sumProdMvPoly G).eval t = finSum (fun i => finProd (fun j => (G i j).eval (t j))) := by
  rw [sumProdMvPoly_eq_weighted, sumProdMvPolyWeighted_eval]
  apply finSum_congr
  intro i
  rw [Rat.one_mul]

theorem sumProdMvPolyWeighted_coeff {k m : Nat} (w : Fin k → Rat)
    (G : Fin k → Fin m → UniPoly) (α : Monomial m) :
    (sumProdMvPolyWeighted w G).coeff α =
      finSum (fun i => w i * finProd (fun j => (G i j).coeff (α.get j))) := by
  unfold sumProdMvPolyWeighted
  rw [mvPolyFinSum_coeff]
  apply finSum_congr
  intro i
  rw [MvPoly.coeff_scale, mvPolyFinProd_liftUniToMv_coeff]

/-! ## Section 4: Computable Hamming Ball and Cardinality Bound -/

/-- Prepend scalar `a` to vector `t : Fin m → Rat` to obtain a point in `Fin (m + 1) → Rat`. -/
def consPoint {m : Nat} (a : Rat) (t : Fin m → Rat) (j : Fin (m + 1)) : Rat :=
  if h : j.val = 0 then a else t ⟨j.val - 1, by omega⟩

@[simp]
theorem consPoint_zero {m : Nat} (a : Rat) (t : Fin m → Rat) :
    consPoint a t ⟨0, Nat.zero_lt_succ m⟩ = a := by
  simp [consPoint]

@[simp]
theorem consPoint_succ {m : Nat} (a : Rat) (t : Fin m → Rat) (j : Fin m) :
    consPoint a t j.succ = t j := by
  simp [consPoint]

theorem consPoint_eta {m : Nat} (t : Fin (m + 1) → Rat) :
    consPoint (t ⟨0, Nat.zero_lt_succ m⟩) (fun j => t j.succ) = t := by
  funext j
  cases j using Fin.cases with
  | zero => simp [consPoint]
  | succ i => simp [consPoint]

/-- Hamming distance from the constant vector `(u, ..., u)`: number of coordinates `j`
with `t j ≠ u`. (T18) -/
def hammingWeightFrom {m : Nat} (u : Rat) (t : Fin m → Rat) : Nat :=
  ((List.finRange m).filter (fun j => decide (t j ≠ u))).length

@[simp]
theorem hammingWeightFrom_zero (u : Rat) (t : Fin 0 → Rat) :
    hammingWeightFrom u t = 0 := rfl

theorem hammingWeightFrom_consPoint {m : Nat} (u a : Rat) (t : Fin m → Rat) :
    hammingWeightFrom u (consPoint a t) =
      (if a = u then 0 else 1) + hammingWeightFrom u t := by
  unfold hammingWeightFrom
  rw [List.finRange_succ, List.filter_cons]
  have h0 : consPoint a t 0 = a := consPoint_zero a t
  rw [h0]
  have hmap_filter :
      ((List.finRange m).map Fin.succ).filter (fun j => decide (consPoint a t j ≠ u)) =
        ((List.finRange m).filter (fun j => decide (t j ≠ u))).map Fin.succ := by
    rw [List.filter_map]
    have hcomp :
        ((fun j => decide (consPoint a t j ≠ u)) ∘ Fin.succ) =
          (fun j => decide (t j ≠ u)) := by
      funext j
      simp [Function.comp_apply, consPoint_succ]
    rw [hcomp]
  by_cases hau : a = u
  · subst hau
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
      Nat.zero_add, hmap_filter, List.length_map]
  · rw [decide_eq_true hau]
    simp only [hau, ↓reduceIte, List.length_cons, hmap_filter, List.length_map]
    omega

/-- Computable Hamming ball of radius `r` around `(u, ..., u)` over alphabet `V`:
contains all `t : Fin m → Rat` with `∀ j, t j ∈ u :: V` and `hammingWeightFrom u t ≤ r`. (T18) -/
def hammingBall : (m r : Nat) → Rat → List Rat → List (Fin m → Rat)
  | 0, _, _, _ => [fun i => Fin.elim0 i]
  | m + 1, 0, u, V =>
      (hammingBall m 0 u V).map (consPoint u)
  | m + 1, r + 1, u, V =>
      (hammingBall m (r + 1) u V).map (consPoint u) ++
      V.flatMap (fun v => (hammingBall m r u V).map (consPoint v))

/-- Exact membership characterization of `hammingBall`. (T18) -/
theorem mem_hammingBall_iff {m r : Nat} {u : Rat} {V : List Rat} {t : Fin m → Rat} :
    t ∈ hammingBall m r u V ↔ (∀ j, t j ∈ u :: V) ∧ hammingWeightFrom u t ≤ r := by
  induction m generalizing r with
  | zero =>
    simp only [hammingBall, List.mem_singleton, hammingWeightFrom_zero, Nat.zero_le, and_true]
    constructor
    · intro _ j; exact Fin.elim0 j
    · intro _; funext i; exact Fin.elim0 i
  | succ m ih =>
    cases r with
    | zero =>
      simp only [hammingBall, List.mem_map]
      constructor
      · rintro ⟨t', ht', rfl⟩
        rcases (ih (r := 0) (t := t')).mp ht' with ⟨hmem', hwt'⟩
        refine ⟨?_, ?_⟩
        · intro j
          cases j using Fin.cases with
          | zero => simp [consPoint]
          | succ i => simp [consPoint, hmem' i]
        · rw [hammingWeightFrom_consPoint]
          simp [hwt']
      · rintro ⟨hmem, hwt⟩
        let t' : Fin m → Rat := fun j => t j.succ
        have heta : consPoint (t 0) t' = t := consPoint_eta t
        rw [← heta, hammingWeightFrom_consPoint] at hwt
        have h0 : t 0 = u := by
          split at hwt
          · assumption
          · omega
        have hwt' : hammingWeightFrom u t' ≤ 0 := by
          split at hwt
          · omega
          · exact absurd h0 ‹_›
        have ht'_mem : t' ∈ hammingBall m 0 u V :=
          (ih (r := 0) (t := t')).mpr ⟨fun j => hmem j.succ, hwt'⟩
        exact ⟨t', ht'_mem, by rw [← h0]; exact heta⟩
    | succ r =>
      simp only [hammingBall, List.mem_append, List.mem_map, List.mem_flatMap]
      constructor
      · rintro (⟨t', ht', rfl⟩ | ⟨v, hv, t', ht', rfl⟩)
        · rcases (ih (r := r + 1) (t := t')).mp ht' with ⟨hmem', hwt'⟩
          refine ⟨?_, ?_⟩
          · intro j
            cases j using Fin.cases with
            | zero => simp [consPoint]
            | succ i => simp [consPoint, hmem' i]
          · rw [hammingWeightFrom_consPoint]
            simp [hwt']
        · rcases (ih (r := r) (t := t')).mp ht' with ⟨hmem', hwt'⟩
          refine ⟨?_, ?_⟩
          · intro j
            cases j using Fin.cases with
            | zero => simp [consPoint, hv]
            | succ i => simp [consPoint, hmem' i]
          · rw [hammingWeightFrom_consPoint]
            split <;> omega
      · rintro ⟨hmem, hwt⟩
        let t' : Fin m → Rat := fun j => t j.succ
        have heta : consPoint (t 0) t' = t := consPoint_eta t
        rw [← heta, hammingWeightFrom_consPoint] at hwt
        by_cases h0 : t 0 = u
        · left
          have hwt' : hammingWeightFrom u t' ≤ r + 1 := by
            split at hwt
            · omega
            · exact absurd h0 ‹_›
          have ht'_mem : t' ∈ hammingBall m (r + 1) u V :=
            (ih (r := r + 1) (t := t')).mpr ⟨fun j => hmem j.succ, hwt'⟩
          exact ⟨t', ht'_mem, by rw [← h0]; exact heta⟩
        · right
          have hv : t 0 ∈ V := by
            rcases List.mem_cons.mp (hmem 0) with heq | hmemV
            · exact absurd heq h0
            · exact hmemV
          have hwt' : hammingWeightFrom u t' ≤ r := by
            split at hwt
            · exact absurd ‹_› h0
            · omega
          have ht'_mem : t' ∈ hammingBall m r u V :=
            (ih (r := r) (t := t')).mpr ⟨fun j => hmem j.succ, hwt'⟩
          exact ⟨t 0, hv, t', ht'_mem, heta⟩

/-- Monotonicity of `hammingBall` in radius `r` and alphabet `V`. (T18) -/
theorem hammingBall_mono {m r₁ r₂ : Nat} {u : Rat} {V₁ V₂ : List Rat}
    (hr : r₁ ≤ r₂) (hV : ∀ v ∈ V₁, v ∈ V₂) :
    ∀ t ∈ hammingBall m r₁ u V₁, t ∈ hammingBall m r₂ u V₂ := by
  intro t ht
  rcases mem_hammingBall_iff.mp ht with ⟨hmem, hwt⟩
  apply mem_hammingBall_iff.mpr
  refine ⟨fun j => ?_, Nat.le_trans hwt hr⟩
  rcases List.mem_cons.mp (hmem j) with rfl | hv
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem u (hV _ hv)

private theorem length_flatMap_le_mul {α β : Type} (l : List α) (f : α → List β) (B : Nat)
    (h : ∀ x ∈ l, (f x).length ≤ B) :
    (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

/-- **Cardinality Upper Bound for `hammingBall` (T18)**:
`(hammingBall m r u V).length ≤ (m * V.length + 1) ^ r`. -/
theorem hammingBall_length_le (m r : Nat) (u : Rat) (V : List Rat) :
    (hammingBall m r u V).length ≤ (m * V.length + 1) ^ r := by
  induction m generalizing r with
  | zero =>
    simp [hammingBall]
  | succ m ih =>
    cases r with
    | zero =>
      simp only [hammingBall, List.length_map, Nat.pow_zero]
      exact ih 0
    | succ r =>
      simp only [hammingBall, List.length_append, List.length_map]
      have hleft : (hammingBall m (r + 1) u V).length ≤ (m * V.length + 1) ^ (r + 1) :=
        ih (r + 1)
      have hright :
          (V.flatMap (fun v => (hammingBall m r u V).map (consPoint v))).length ≤
            V.length * (m * V.length + 1) ^ r := by
        apply length_flatMap_le_mul
        intro v _
        rw [List.length_map]
        exact ih r
      have hbase_le : m * V.length + 1 ≤ (m + 1) * V.length + 1 := by
        rw [Nat.succ_mul]
        omega
      have hpow_le : (m * V.length + 1) ^ r ≤ ((m + 1) * V.length + 1) ^ r :=
        Nat.pow_le_pow_left hbase_le r
      calc
        (hammingBall m (r + 1) u V).length +
            (V.flatMap (fun v => (hammingBall m r u V).map (consPoint v))).length
            ≤ (m * V.length + 1) ^ (r + 1) + V.length * (m * V.length + 1) ^ r :=
              Nat.add_le_add hleft hright
        _ = (m * V.length + 1) ^ r * (m * V.length + 1) + (m * V.length + 1) ^ r * V.length := by
              rw [Nat.pow_succ, Nat.mul_comm V.length]
        _ = (m * V.length + 1) ^ r * ((m + 1) * V.length + 1) := by
              rw [← Nat.mul_add, Nat.succ_mul]
              congr 1
              omega
        _ ≤ ((m + 1) * V.length + 1) ^ r * ((m + 1) * V.length + 1) :=
              Nat.mul_le_mul_right _ hpow_le
        _ = ((m + 1) * V.length + 1) ^ (r + 1) := (Nat.pow_succ _ _).symm

/-! ## Section 5: Core T18 Elimination Theorem -/

private theorem posNatPoints_mono_local {a b : Nat} (h : a ≤ b) :
    ∀ v ∈ HittingSet.posNatPoints a, v ∈ HittingSet.posNatPoints b := by
  intro v hv
  rcases List.mem_map.mp hv with ⟨j, hj, rfl⟩
  exact List.mem_map.mpr ⟨j, List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp hj) h), rfl⟩

/-- Extract the head exponent `α.get 0` of a monomial in `m + 1` variables. -/
private def headExp {m : Nat} (α : Monomial (m + 1)) : Nat :=
  α.get ⟨0, Nat.zero_lt_succ m⟩

/-- Extract the tail monomial `fun j => α.get j.succ` in `m` variables. -/
private def tailMon {m : Nat} (α : Monomial (m + 1)) : Monomial m :=
  Monomial.ofFn (fun j => α.get j.succ)

/-- Univariate coefficient polynomial in `t_0` for tail monomial `α` in `sumProdMvPolyWeighted w G`. -/
private def headCoeffPoly {k m : Nat} (w : Fin k → Rat) (G : Fin k → Fin (m + 1) → UniPoly)
    (α : Monomial m) : UniPoly :=
  uniFinSum (fun i =>
    UniPoly.scale (w i * finProd (fun j => (G i j.succ).coeff (α.get j)))
      (G i ⟨0, Nat.zero_lt_succ m⟩))

private theorem headCoeffPoly_sparsity_le {k m s : Nat} (w : Fin k → Rat)
    (G : Fin k → Fin (m + 1) → UniPoly) (hsp : ∀ i j, (G i j).sparsity ≤ s)
    (α : Monomial m) :
    (headCoeffPoly w G α).sparsity ≤ k * s := by
  apply uniFinSum_sparsity_le
  intro i
  exact Nat.le_trans (UniPoly.sparsity_scale_le _ _) (hsp i ⟨0, Nat.zero_lt_succ m⟩)

private theorem headCoeffPoly_coeff {k m : Nat} (w : Fin k → Rat)
    (G : Fin k → Fin (m + 1) → UniPoly) (α : Monomial (m + 1)) :
    (headCoeffPoly w G (tailMon α)).coeff (headExp α) =
      (sumProdMvPolyWeighted w G).coeff α := by
  rw [headCoeffPoly, uniFinSum_coeff, sumProdMvPolyWeighted_coeff]
  apply finSum_congr
  intro i
  rw [UniPoly.coeff_scale, finProd_succ]
  have htail :
      finProd (fun j : Fin m => (G i j.succ).coeff ((tailMon α).get j)) =
        finProd (fun j : Fin m => (G i j.succ).coeff (α.get j.succ)) := by
    apply finProd_congr
    intro j
    simp [tailMon]
  rw [htail]
  unfold headExp
  grind

private theorem headCoeffPoly_eval {k m : Nat} (w : Fin k → Rat)
    (G : Fin k → Fin (m + 1) → UniPoly) (α : Monomial m) (v : Rat) :
    (headCoeffPoly w G α).eval v =
      (sumProdMvPolyWeighted (fun i => w i * (G i ⟨0, Nat.zero_lt_succ m⟩).eval v)
        (fun i j => G i j.succ)).coeff α := by
  rw [headCoeffPoly, uniFinSum_eval, sumProdMvPolyWeighted_coeff]
  apply finSum_congr
  intro i
  rw [UniPoly.eval_scale]
  grind

/-- **Weighted Sum-of-Products Hamming-Ball Elimination Theorem (T18 core)**:
if a weighted sum of `k` products of `s`-sparse univariate factors in `m` disjoint variables
vanishes on the Hamming ball of radius `k - 1` around a simultaneous non-root `u` over
`posNatPoints (k * s)`, then it is identically zero as a polynomial in `MvPoly m`. -/
theorem sumProdMvPolyWeighted_eq_zero_of_hammingBall
    {k m s : Nat} (w : Fin k → Rat) (G : Fin k → Fin m → UniPoly)
    (hsp : ∀ i j, (G i j).sparsity ≤ s)
    (u : Rat)
    (hu : ∀ i j, G i j ≠ 0 → (G i j).eval u ≠ 0)
    (hzero : ∀ t ∈ hammingBall m (k - 1) u (HittingSet.posNatPoints (k * s)),
      (sumProdMvPolyWeighted w G).eval t = 0) :
    sumProdMvPolyWeighted w G = 0 := by
  induction k generalizing m with
  | zero =>
    exact sumProdMvPolyWeighted_zero_k w G
  | succ k' ih_k =>
    induction m generalizing w with
    | zero =>
      -- Every factor product over `Fin 0` is `1`, so the polynomial is a constant `finSum w`.
      let t0 : Fin 0 → Rat := fun i => Fin.elim0 i
      have ht0_mem : t0 ∈ hammingBall 0 (k' + 1 - 1) u (HittingSet.posNatPoints ((k' + 1) * s)) := by
        simp [hammingBall, t0]
      have hsum0 : finSum w = 0 := by
        have hv := hzero t0 ht0_mem
        rw [sumProdMvPolyWeighted_eval] at hv
        have heq : finSum (fun i => w i * finProd (fun j : Fin 0 => (G i j).eval (t0 j))) = finSum w := by
          apply finSum_congr
          intro i
          rw [finProd_zero, Rat.mul_one]
        rwa [heq] at hv
      apply MvPoly.ext
      intro α
      rw [sumProdMvPolyWeighted_coeff, MvPoly.coeff_zero]
      have heq : finSum (fun i => w i * finProd (fun j : Fin 0 => (G i j).coeff (α.get j))) = finSum w := by
        apply finSum_congr
        intro i
        rw [finProd_zero, Rat.mul_one]
      rw [heq, hsum0]
    | succ m' ih_m =>
      let i0 : Fin (k' + 1) := ⟨0, Nat.zero_lt_succ k'⟩
      let j0 : Fin (m' + 1) := ⟨0, Nat.zero_lt_succ m'⟩
      let V := HittingSet.posNatPoints ((k' + 1) * s)
      by_cases hg0 : G i0 j0 = 0
      · -- Row `0` is identically zero because its first factor is `0`; drop row `0` and apply `ih_k`.
        let w_rest : Fin k' → Rat := fun i => w i.succ
        let G_rest : Fin k' → Fin (m' + 1) → UniPoly := fun i j => G i.succ j
        have hdrop : sumProdMvPolyWeighted w G = sumProdMvPolyWeighted w_rest G_rest := by
          apply MvPoly.ext
          intro α
          rw [sumProdMvPolyWeighted_coeff, sumProdMvPolyWeighted_coeff, finSum_succ]
          have hrow0 : w i0 * finProd (fun j => (G i0 j).coeff (α.get j)) = 0 := by
            rw [finProd_succ, hg0, UniPoly.coeff_zero, Rat.zero_mul, Rat.mul_zero]
          change w i0 * finProd (fun j => (G i0 j).coeff (α.get j)) + _ = _
          rw [hrow0, Rat.zero_add]
        rw [hdrop]
        apply ih_k w_rest G_rest
          (fun i j => hsp i.succ j)
          (fun i j hne => hu i.succ j hne)
        intro t ht
        have ht_big : t ∈ hammingBall (m' + 1) (k' + 1 - 1) u V :=
          hammingBall_mono (by omega)
            (posNatPoints_mono_local (Nat.mul_le_mul_right s (Nat.le_succ k'))) t ht
        rw [← hdrop]
        exact hzero t ht_big
      · -- `G 0 0 ≠ 0`, hence `(G 0 0).eval u ≠ 0`.
        have hgu_ne : (G i0 j0).eval u ≠ 0 := hu i0 j0 hg0
        -- Step A (Inner IH on `m'`): substituting `t_0 = u` yields a polynomial `F_u = 0`.
        let w_u : Fin (k' + 1) → Rat := fun i => w i * (G i j0).eval u
        let G_tail : Fin (k' + 1) → Fin m' → UniPoly := fun i j => G i j.succ
        have hFu_zero : sumProdMvPolyWeighted w_u G_tail = 0 := by
          apply ih_m w_u G_tail
            (fun i j => hsp i j.succ)
            (fun i j hne => hu i j.succ hne)
          intro t' ht'
          have hcons_mem : consPoint u t' ∈ hammingBall (m' + 1) (k' + 1 - 1) u V := by
            rcases mem_hammingBall_iff.mp ht' with ⟨hmem', hwt'⟩
            apply mem_hammingBall_iff.mpr
            refine ⟨fun j => ?_, ?_⟩
            · cases j using Fin.cases with
              | zero => simp [consPoint]
              | succ r =>
                simp only [consPoint_succ]
                exact hmem' r
            · rw [hammingWeightFrom_consPoint]
              simp only [↓reduceIte, Nat.zero_add]
              exact hwt'
          have hv := hzero (consPoint u t') hcons_mem
          rw [sumProdMvPolyWeighted_eval] at hv ⊢
          have heq :
              finSum (fun i => w_u i * finProd (fun j => (G_tail i j).eval (t' j))) =
                finSum (fun i => w i * finProd (fun j => (G i j).eval (consPoint u t' j))) := by
            apply finSum_congr
            intro i
            rw [finProd_succ]
            have h0 : consPoint u t' j0 = u := consPoint_zero u t'
            have hrest :
                finProd (fun j : Fin m' => (G i j.succ).eval (consPoint u t' j.succ)) =
                  finProd (fun j : Fin m' => (G_tail i j).eval (t' j)) := by
              apply finProd_congr
              intro j
              simp [G_tail, consPoint_succ]
            change w i * (G i j0).eval u * finProd (fun j => (G_tail i j).eval (t' j)) =
              w i * ((G i j0).eval (consPoint u t' j0) *
                finProd (fun j => (G i j.succ).eval (consPoint u t' j.succ)))
            rw [h0, hrest, Rat.mul_assoc]
          rw [heq, hv]
        -- Step B (Outer IH on `k'`): for every `v ∈ V`, eliminating row `0` yields `F_elim v = 0`.
        let w_elim (v : Rat) : Fin k' → Rat := fun i =>
          w i.succ * ((G i0 j0).eval u * (G i.succ j0).eval v -
            (G i0 j0).eval v * (G i.succ j0).eval u)
        let G_elim : Fin k' → Fin m' → UniPoly := fun i j => G i.succ j.succ
        have hFelim_zero : ∀ v ∈ V, sumProdMvPolyWeighted (w_elim v) G_elim = 0 := by
          intro v hv
          by_cases hk' : k' = 0
          · apply MvPoly.ext
            intro β
            rw [sumProdMvPolyWeighted_coeff, MvPoly.coeff_zero]
            unfold finSum
            have hnil : List.finRange k' = [] := by
              rw [hk']
              rfl
            rw [hnil]
            rfl
          · apply ih_k (w_elim v) G_elim
              (fun i j => hsp i.succ j.succ)
              (fun i j hne => hu i.succ j.succ hne)
            intro t' ht'
            have ht'_mem : consPoint v t' ∈ hammingBall (m' + 1) (k' + 1 - 1) u V := by
              rcases mem_hammingBall_iff.mp ht' with ⟨hmem', hwt'⟩
              apply mem_hammingBall_iff.mpr
              refine ⟨fun j => ?_, ?_⟩
              · cases j using Fin.cases with
                | zero => simp [consPoint, hv]
                | succ r =>
                  simp only [consPoint_succ]
                  rcases List.mem_cons.mp (hmem' r) with rfl | hrV
                  · exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem u
                      (posNatPoints_mono_local (Nat.mul_le_mul_right s (Nat.le_succ k')) _ hrV)
              · rw [hammingWeightFrom_consPoint]
                split <;> omega
            have hFv : (sumProdMvPolyWeighted w G).eval (consPoint v t') = 0 :=
              hzero (consPoint v t') ht'_mem
            have hFu_t' : (sumProdMvPolyWeighted w_u G_tail).eval t' = 0 := by
              rw [hFu_zero, MvPoly.eval_zero]
            have hcomb :
                (sumProdMvPolyWeighted (w_elim v) G_elim).eval t' =
                  (G i0 j0).eval u * (sumProdMvPolyWeighted w G).eval (consPoint v t') -
                    (G i0 j0).eval v * (sumProdMvPolyWeighted w_u G_tail).eval t' := by
              rw [sumProdMvPolyWeighted_eval, sumProdMvPolyWeighted_eval,
                sumProdMvPolyWeighted_eval, ← finSum_mul_left, ← finSum_mul_left, ← finSum_sub,
                finSum_succ]
              have hrow0 :
                  (G i0 j0).eval u * (w i0 * finProd (fun j => (G i0 j).eval (consPoint v t' j))) -
                    (G i0 j0).eval v * (w_u i0 * finProd (fun j => (G_tail i0 j).eval (t' j))) = 0 := by
                rw [finProd_succ]
                have h0v : consPoint v t' j0 = v := consPoint_zero v t'
                have hrest :
                    finProd (fun j : Fin m' => (G i0 j.succ).eval (consPoint v t' j.succ)) =
                      finProd (fun j : Fin m' => (G_tail i0 j).eval (t' j)) :=
                  finProd_congr _ _ (fun j => by simp [G_tail, consPoint_succ])
                change (G i0 j0).eval u * (w i0 * ((G i0 j0).eval (consPoint v t' j0) *
                    finProd (fun j => (G i0 j.succ).eval (consPoint v t' j.succ)))) -
                  (G i0 j0).eval v * ((w i0 * (G i0 j0).eval u) *
                    finProd (fun j => (G_tail i0 j).eval (t' j))) = 0
                rw [h0v, hrest]
                grind
              change finSum _ =
                ((G i0 j0).eval u * (w i0 * finProd (fun j => (G i0 j).eval (consPoint v t' j))) -
                  (G i0 j0).eval v * (w_u i0 * finProd (fun j => (G_tail i0 j).eval (t' j)))) +
                finSum _
              rw [hrow0, Rat.zero_add]
              apply finSum_congr
              intro i
              rw [finProd_succ]
              have h0v : consPoint v t' j0 = v := consPoint_zero v t'
              have hrest :
                  finProd (fun j : Fin m' => (G i.succ j.succ).eval (consPoint v t' j.succ)) =
                    finProd (fun j : Fin m' => (G_elim i j).eval (t' j)) :=
                finProd_congr _ _ (fun j => by simp [G_elim, consPoint_succ])
              change (w i.succ * ((G i0 j0).eval u * (G i.succ j0).eval v -
                  (G i0 j0).eval v * (G i.succ j0).eval u)) *
                  finProd (fun j => (G_elim i j).eval (t' j)) =
                (G i0 j0).eval u * (w i.succ * ((G i.succ j0).eval (consPoint v t' j0) *
                  finProd (fun j => (G i.succ j.succ).eval (consPoint v t' j.succ)))) -
                (G i0 j0).eval v * ((w i.succ * (G i.succ j0).eval u) *
                  finProd (fun j => (G_elim i j).eval (t' j)))
              rw [h0v, hrest]
              grind
            rw [hcomb, hFv, hFu_t']
            grind
        -- Step C (Descartes positive-root bound): every coefficient polynomial `headCoeffPoly w G α`
        -- has sparsity `≤ (k' + 1) * s` and vanishes on `V = posNatPoints ((k' + 1) * s)`, hence is `0`.
        have hhead_zero : ∀ α : Monomial m', headCoeffPoly w G α = 0 := by
          intro α
          apply Decidable.byContradiction
          intro hne
          have hsp_α : (headCoeffPoly w G α).sparsity ≤ (k' + 1) * s :=
            headCoeffPoly_sparsity_le w G hsp α
          rcases HittingSet.exists_pos_witness (headCoeffPoly w G α) ((k' + 1) * s) hsp_α hne with
            ⟨v, hv_mem, hv_ne⟩
          have hcoeff_elim :
              (sumProdMvPolyWeighted (w_elim v) G_elim).coeff α =
                (G i0 j0).eval u * (headCoeffPoly w G α).eval v -
                  (G i0 j0).eval v * (sumProdMvPolyWeighted w_u G_tail).coeff α := by
            rw [headCoeffPoly_eval, sumProdMvPolyWeighted_coeff,
              sumProdMvPolyWeighted_coeff, sumProdMvPolyWeighted_coeff,
              ← finSum_mul_left, ← finSum_mul_left, ← finSum_sub, finSum_succ]
            have hrow0 :
                (G i0 j0).eval u * ((w i0 * (G i0 j0).eval v) *
                    finProd (fun j => (G i0 j.succ).coeff (α.get j))) -
                  (G i0 j0).eval v * (w_u i0 *
                    finProd (fun j => (G_tail i0 j).coeff (α.get j))) = 0 := by
              change (G i0 j0).eval u * ((w i0 * (G i0 j0).eval v) *
                  finProd (fun j => (G i0 j.succ).coeff (α.get j))) -
                (G i0 j0).eval v * ((w i0 * (G i0 j0).eval u) *
                  finProd (fun j => (G i0 j.succ).coeff (α.get j))) = 0
              grind
            change finSum _ =
              ((G i0 j0).eval u * ((w i0 * (G i0 j0).eval v) *
                  finProd (fun j => (G i0 j.succ).coeff (α.get j))) -
                (G i0 j0).eval v * (w_u i0 *
                  finProd (fun j => (G_tail i0 j).coeff (α.get j)))) +
              finSum _
            rw [hrow0, Rat.zero_add]
            apply finSum_congr
            intro i
            change (w i.succ * ((G i0 j0).eval u * (G i.succ j0).eval v -
                (G i0 j0).eval v * (G i.succ j0).eval u)) *
                finProd (fun j => (G i.succ j.succ).coeff (α.get j)) =
              (G i0 j0).eval u * ((w i.succ * (G i.succ j0).eval v) *
                finProd (fun j => (G i.succ j.succ).coeff (α.get j))) -
              (G i0 j0).eval v * ((w i.succ * (G i.succ j0).eval u) *
                finProd (fun j => (G i.succ j.succ).coeff (α.get j)))
            grind
          rw [hFelim_zero v hv_mem, MvPoly.coeff_zero, hFu_zero, MvPoly.coeff_zero,
            Rat.mul_zero] at hcoeff_elim
          have hmul0 : (G i0 j0).eval u * (headCoeffPoly w G α).eval v = 0 := by grind
          rcases Rat.mul_eq_zero.mp hmul0 with h1 | h2
          · exact hgu_ne h1
          · exact hv_ne h2
        -- Step D: Every monomial coefficient of `sumProdMvPolyWeighted w G` is `0`.
        apply MvPoly.ext
        intro α
        rw [← headCoeffPoly_coeff, hhead_zero (tailMon α), UniPoly.coeff_zero, MvPoly.coeff_zero]

/-- **Core T18 Cancellation & Elimination Theorem**:
if `sumProdMvPoly G` (with all `G i j` of sparsity `≤ s`) vanishes on the Hamming ball of
radius `k - 1` around a simultaneous non-root `u` over `posNatPoints (k * s)`, then
`sumProdMvPoly G = 0`. -/
theorem sumProdMvPoly_eq_zero_of_hammingBall
    {k m s : Nat} (G : Fin k → Fin m → UniPoly)
    (hsp : ∀ i j, (G i j).sparsity ≤ s)
    (u : Rat)
    (hu : ∀ i j, G i j ≠ 0 → (G i j).eval u ≠ 0)
    (hzero : ∀ t ∈ hammingBall m (k - 1) u (HittingSet.posNatPoints (k * s)),
      (sumProdMvPoly G).eval t = 0) :
    sumProdMvPoly G = 0 := by
  rw [sumProdMvPoly_eq_weighted]
  apply sumProdMvPolyWeighted_eq_zero_of_hammingBall (fun _ => 1) G hsp u hu
  intro t ht
  rw [← sumProdMvPoly_eq_weighted]
  exact hzero t ht

/-- **Universal `u`-Existence Wrapper (T18)**:
removing the explicit `u` parameter by quantifying over all `u ∈ posNatPoints (k * m * (s - 1) + 1)`
(which is guaranteed by Descartes' rule to contain a simultaneous non-root of all nonzero `G i j`). -/
theorem sumProdMvPoly_eq_zero_of_hammingBall_all_u
    {k m s : Nat} (G : Fin k → Fin m → UniPoly)
    (hsp : ∀ i j, (G i j).sparsity ≤ s)
    (hzero : ∀ u ∈ HittingSet.posNatPoints (k * m * (s - 1) + 1),
      ∀ t ∈ hammingBall m (k - 1) u (HittingSet.posNatPoints (k * s)),
        (sumProdMvPoly G).eval t = 0) :
    sumProdMvPoly G = 0 := by
  let allFactors : List UniPoly :=
    (List.finRange k).flatMap (fun i => (List.finRange m).map (fun j => G i j))
  let nzFactors : List UniPoly := allFactors.filter (fun g => decide (g ≠ 0))
  have hlen_all : allFactors.length ≤ k * m := by
    have h := length_flatMap_le_mul (List.finRange k)
      (fun i => (List.finRange m).map (fun j => G i j)) m
      (fun _ _ => by simp)
    simpa [allFactors, List.length_finRange] using h
  have hlen_nz : nzFactors.length ≤ k * m :=
    Nat.le_trans (List.length_filter_le _ _) hlen_all
  have hnz_sp : ∀ g ∈ nzFactors, g.sparsity ≤ s := by
    intro g hg
    have hall := (List.mem_filter.mp hg).1
    rcases List.mem_flatMap.mp hall with ⟨i, _, hi⟩
    rcases List.mem_map.mp hi with ⟨j, _, rfl⟩
    exact hsp i j
  have hnz_ne : ∀ g ∈ nzFactors, g ≠ 0 := by
    intro g hg
    exact of_decide_eq_true (List.mem_filter.mp hg).2
  rcases HittingSet.exists_simultaneous_pos_nonroot nzFactors s hnz_sp hnz_ne with
    ⟨u, hu_mem_nz, hu_nonroot⟩
  have hu_mem : u ∈ HittingSet.posNatPoints (k * m * (s - 1) + 1) :=
    posNatPoints_mono_local
      (Nat.add_le_add_right (Nat.mul_le_mul_right (s - 1) hlen_nz) 1) u hu_mem_nz
  apply sumProdMvPoly_eq_zero_of_hammingBall G hsp u
  · intro i j hne
    have hmem_all : G i j ∈ allFactors :=
      List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
        List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
    have hmem_nz : G i j ∈ nzFactors :=
      List.mem_filter.mpr ⟨hmem_all, decide_eq_true hne⟩
    exact hu_nonroot (G i j) hmem_nz
  · exact hzero u hu_mem

/-! ## Section 6: Structural Cancellation Corollary for `k = 2` (T18) -/

private def listMaxNat : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMaxNat xs)

private theorem le_listMaxNat {x : Nat} {xs : List Nat} (hx : x ∈ xs) :
    x ≤ listMaxNat xs := by
  induction xs with
  | nil => cases hx
  | cons a rest ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hx') (Nat.le_max_right _ _)

/-- **Structural Cancellation Characterization for `k = 2` (T18)**:
if two products of nonzero univariate polynomials in `m` disjoint variables are equal,
`∏_j a_j(t_j) = ∏_j b_j(t_j)`, then there exist nonzero scalars `lam : Fin m → Rat` such that
`a_j = lam_j • b_j` for every `j` and `∏_j lam_j = 1`. -/
theorem two_product_cancellation_proportional {m : Nat} (a b : Fin m → UniPoly)
    (ha : ∀ j, a j ≠ 0) (hb : ∀ j, b j ≠ 0)
    (heq : mvPolyFinProd (fun j => liftUniToMv j (a j)) =
      mvPolyFinProd (fun j => liftUniToMv j (b j))) :
    ∃ lam : Fin m → Rat,
      (∀ j, lam j ≠ 0) ∧
      (∀ j, a j = UniPoly.scale (lam j) (b j)) ∧
      finProd lam = 1 := by
  -- Find a simultaneous non-root `u` of all `a j` and `b j`
  let ps : List UniPoly := (List.finRange m).map a ++ (List.finRange m).map b
  let s := listMaxNat (ps.map UniPoly.sparsity)
  have hps_sp : ∀ p ∈ ps, p.sparsity ≤ s := fun p hp =>
    le_listMaxNat (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have hps_ne : ∀ p ∈ ps, p ≠ 0 := by
    intro p hp
    rcases List.mem_append.mp hp with ha_mem | hb_mem
    · rcases List.mem_map.mp ha_mem with ⟨j, _, rfl⟩; exact ha j
    · rcases List.mem_map.mp hb_mem with ⟨j, _, rfl⟩; exact hb j
  rcases HittingSet.exists_simultaneous_pos_nonroot ps s hps_sp hps_ne with
    ⟨u, _, hu_nonroot⟩
  have hau : ∀ j : Fin m, (a j).eval u ≠ 0 := fun j =>
    hu_nonroot (a j) (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)))
  have hbu : ∀ j : Fin m, (b j).eval u ≠ 0 := fun j =>
    hu_nonroot (b j) (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)))
  -- Define `lam j := (a j).eval u / (b j).eval u`
  let lam : Fin m → Rat := fun j => (a j).eval u / (b j).eval u
  have hlam_mul : ∀ j, lam j * (b j).eval u = (a j).eval u := by
    intro j
    dsimp only [lam]
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (hbu j), Rat.mul_one]
  have hlam_ne : ∀ j, lam j ≠ 0 := by
    intro j h0
    have hmul := hlam_mul j
    rw [h0, Rat.zero_mul] at hmul
    exact hau j hmul.symm
  -- Evaluating `heq` at `(u, ..., u)` yields `∏_j (a j).eval u = ∏_j (b j).eval u`
  have heval_eq : ∀ t : Fin m → Rat,
      finProd (fun j => (a j).eval (t j)) = finProd (fun j => (b j).eval (t j)) := by
    intro t
    have h := congrArg (fun p : MvPoly m => p.eval t) heq
    rw [mvPolyFinProd_eval, mvPolyFinProd_eval] at h
    have ha_t : finProd (fun j => (liftUniToMv j (a j)).eval t) = finProd (fun j => (a j).eval (t j)) :=
      finProd_congr _ _ (fun j => liftUniToMv_eval j (a j) t)
    have hb_t : finProd (fun j => (liftUniToMv j (b j)).eval t) = finProd (fun j => (b j).eval (t j)) :=
      finProd_congr _ _ (fun j => liftUniToMv_eval j (b j) t)
    rwa [ha_t, hb_t] at h
  have hprod_u : finProd (fun j => (a j).eval u) = finProd (fun j => (b j).eval u) :=
    heval_eq (fun _ => u)
  have hprod_bu_ne : finProd (fun j => (b j).eval u) ≠ 0 := finProd_ne_zero _ hbu
  -- Show `finProd lam = 1`
  have hprod_lam : finProd lam = 1 := by
    have hmul_prod : finProd lam * finProd (fun j => (b j).eval u) = finProd (fun j => (b j).eval u) := by
      rw [← finProd_mul]
      calc finProd (fun j => lam j * (b j).eval u)
          = finProd (fun j => (a j).eval u) := finProd_congr _ _ hlam_mul
        _ = finProd (fun j => (b j).eval u) := hprod_u
    have hdiff : (finProd lam - 1) * finProd (fun j => (b j).eval u) = 0 := by
      have : (finProd lam - 1) * finProd (fun j => (b j).eval u) =
          finProd lam * finProd (fun j => (b j).eval u) - finProd (fun j => (b j).eval u) := by
        grind
      rw [this, hmul_prod]
      grind
    rcases Rat.mul_eq_zero.mp hdiff with h1 | h2
    · grind
    · exact absurd h2 hprod_bu_ne
  -- Show `a j₀ = UniPoly.scale (lam j₀) (b j₀)` for every `j₀`
  have hprop : ∀ j₀ : Fin m, a j₀ = UniPoly.scale (lam j₀) (b j₀) := by
    intro j₀
    have hsub0 : a j₀ - UniPoly.scale (lam j₀) (b j₀) = 0 := by
      apply UniPoly.eq_zero_of_eval_eq_zero_all
      intro v
      let t_v : Fin m → Rat := fun j => if j = j₀ then v else u
      have hv := heval_eq t_v
      let Pa := ((List.finRange m).map (fun j => if j = j₀ then (1 : Rat) else (a j).eval u)).prod
      let Pb := ((List.finRange m).map (fun j => if j = j₀ then (1 : Rat) else (b j).eval u)).prod
      have hPa_eq : finProd (fun j => (a j).eval (t_v j)) = (a j₀).eval v * Pa := by
        unfold finProd
        rw [rat_prod_map_extract (List.finRange m) (fun j => (a j).eval (t_v j)) j₀
          (List.nodup_finRange m) (List.mem_finRange j₀)]
        simp only [t_v, ↓reduceIte]
        congr 1
        apply rat_prod_map_congr
        intro j _
        by_cases hj : j = j₀ <;> simp [hj]
      have hPb_eq : finProd (fun j => (b j).eval (t_v j)) = (b j₀).eval v * Pb := by
        unfold finProd
        rw [rat_prod_map_extract (List.finRange m) (fun j => (b j).eval (t_v j)) j₀
          (List.nodup_finRange m) (List.mem_finRange j₀)]
        simp only [t_v, ↓reduceIte]
        congr 1
        apply rat_prod_map_congr
        intro j _
        by_cases hj : j = j₀ <;> simp [hj]
      have hPa_u : (a j₀).eval u * Pa = finProd (fun j => (a j).eval u) :=
        (rat_prod_map_extract (List.finRange m) (fun j => (a j).eval u) j₀
          (List.nodup_finRange m) (List.mem_finRange j₀)).symm
      have hPb_u : (b j₀).eval u * Pb = finProd (fun j => (b j).eval u) :=
        (rat_prod_map_extract (List.finRange m) (fun j => (b j).eval u) j₀
          (List.nodup_finRange m) (List.mem_finRange j₀)).symm
      have hPb_ne : Pb ≠ 0 := by
        apply rat_prod_map_ne_zero
        intro j _
        by_cases hj : j = j₀
        · simp [hj]
        · simp [hj, hbu j]
      rw [hPa_eq, hPb_eq] at hv
      have hcross_Pb : ((a j₀).eval v * (b j₀).eval u) * Pb = ((b j₀).eval v * (a j₀).eval u) * Pb := by
        calc
          ((a j₀).eval v * (b j₀).eval u) * Pb
              = (a j₀).eval v * ((b j₀).eval u * Pb) := Rat.mul_assoc _ _ _
          _ = (a j₀).eval v * ((a j₀).eval u * Pa) := by rw [hPb_u, ← hprod_u, ← hPa_u]
          _ = (a j₀).eval u * ((a j₀).eval v * Pa) := by grind
          _ = (a j₀).eval u * ((b j₀).eval v * Pb) := by rw [hv]
          _ = ((b j₀).eval v * (a j₀).eval u) * Pb := by grind
      have hdiff_Pb : ((a j₀).eval v * (b j₀).eval u - (b j₀).eval v * (a j₀).eval u) * Pb = 0 := by
        have : ((a j₀).eval v * (b j₀).eval u - (b j₀).eval v * (a j₀).eval u) * Pb =
            ((a j₀).eval v * (b j₀).eval u) * Pb - ((b j₀).eval v * (a j₀).eval u) * Pb := by
          grind
        rw [this, hcross_Pb]
        grind
      have hcross : (a j₀).eval v * (b j₀).eval u = (b j₀).eval v * (a j₀).eval u := by
        rcases Rat.mul_eq_zero.mp hdiff_Pb with h1 | h2
        · grind
        · exact absurd h2 hPb_ne
      rw [UniPoly.eval_sub, UniPoly.eval_scale]
      have hscaled : ((a j₀).eval v - lam j₀ * (b j₀).eval v) * (b j₀).eval u = 0 := by
        have h1 : ((a j₀).eval v - lam j₀ * (b j₀).eval v) * (b j₀).eval u =
            (a j₀).eval v * (b j₀).eval u - (b j₀).eval v * (lam j₀ * (b j₀).eval u) := by
          grind
        rw [h1, hlam_mul j₀, hcross]
        grind
      rcases Rat.mul_eq_zero.mp hscaled with h1 | h2
      · exact h1
      · exact absurd h2 (hbu j₀)
    apply UniPoly.ext
    intro e
    have hc := congrArg (fun p : UniPoly => p.coeff e) hsub0
    rw [UniPoly.coeff_sub, UniPoly.coeff_zero] at hc
    grind
  exact ⟨lam, hlam_ne, hprop, hprod_lam⟩

end VerifiedDifferentialTesting.OpenProblems
