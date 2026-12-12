import VerifiedDifferentialTesting.Algebra.PolyCore
import VerifiedDifferentialTesting.Algebra.Vandermonde

/-!
# Univariate Sparse PIT Completeness and Purely Algebraic Descartes' Rule of Signs (Roadmap Task T09)

This module provides two foundational hitting-set engines for sparse univariate polynomials
`UniPoly` over `Rat`:

1. **T09 (Univariate sparse PIT completeness via Vandermonde `{2^j | j < m}`)**:
   - `uniTestPoints m = [2^0, 2^1, ..., 2^(m-1)]`
   - `uni_sparse_pit_complete`, `uni_sparse_pit_iff`, `exists_uni_witness`
2. **Purely Algebraic Descartes' Rule of Signs over `Rat` (for P5 positive-root bounds)**:
   - `signVariations` on coefficient lists and `UniPoly.signVariations` on sparse polynomials
   - `signVariations_le_pred_length`
   - `signVariations_mul_X_sub_pos`: elementary Laguerre/Gauss/Wang sign-variation step lemma
     (`q.signVariations + 1 ≤ ((X - const r) * q).signVariations` for `q ≠ 0`, `r > 0`),
     proved 100% algebraically over `Rat` with zero calculus
   - `card_pos_roots_le_signVariations` and `card_pos_roots_lt_sparsity`
   - Positive-integer hitting lemmas `posNatPoints`, `exists_pos_witness`, and
     `exists_simultaneous_pos_nonroot`.

Zero external dependencies: pure Lean 4.36.0.
-/

namespace VerifiedDifferentialTesting.HittingSet

open VerifiedDifferentialTesting.Algebra

/-! ## Section 1: T09 — Univariate Sparse PIT Completeness via Vandermonde -/

private theorem rat_foldl_add_eq_sum (l : List Rat) :
    l.foldl (· + ·) 0 = l.sum := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.foldl_cons, Rat.zero_add, List.sum_cons]
    rw [foldl_add_shift a tl, ih]

private theorem exists_lt_of_not_forall_lt (P : Nat → Prop) [DecidablePred P] (m : Nat)
    (h : ¬ ∀ j, j < m → P j) : ∃ j, j < m ∧ ¬ P j := by
  induction m with
  | zero =>
    exfalso
    exact h (fun _ hj => by omega)
  | succ m ih =>
    by_cases hm : P m
    · have hprev : ¬ ∀ j, j < m → P j := by
        intro hall
        apply h
        intro j hj
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
        · exact hm
        · exact hall j hlt
      rcases ih hprev with ⟨j, hjm, hnj⟩
      exact ⟨j, Nat.lt_succ_of_lt hjm, hnj⟩
    · exact ⟨m, Nat.lt_succ_self m, hm⟩

private theorem exists_mem_of_not_forall_mem {α : Type} (l : List α)
    (P : α → Prop) [DecidablePred P] (h : ¬ ∀ x ∈ l, P x) :
    ∃ x ∈ l, ¬ P x := by
  induction l with
  | nil =>
    exfalso
    exact h (fun _ hx => absurd hx List.not_mem_nil)
  | cons a rest ih =>
    by_cases ha : P a
    · have hrest : ¬ ∀ x ∈ rest, P x := by
        intro hall
        apply h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ha
        · exact hall x hx'
      rcases ih hrest with ⟨x, hx, hnx⟩
      exact ⟨x, List.mem_cons_of_mem a hx, hnx⟩
    · exact ⟨a, List.mem_cons_self .., ha⟩

/-- Dyadic univariate test point set `{2^0, 2^1, ..., 2^(m-1)}` for `m`-sparse PIT. (T09) -/
def uniTestPoints (m : Nat) : List Rat :=
  (List.range m).map (fun j => (2 : Rat) ^ j)

/-- **T09 (Univariate sparse PIT completeness)**:
if `g : UniPoly` has sparsity `≤ m` and vanishes at `2^j` for all `j < m`, then `g = 0`. -/
theorem uni_sparse_pit_complete (g : UniPoly) (m : Nat)
    (hsp : g.sparsity ≤ m)
    (hzero : ∀ j : Nat, j < m → g.eval ((2 : Rat) ^ j) = 0) :
    g = 0 := by
  have hsys : ∀ j : Nat, j < m →
      (g.terms.map (fun (e, c) => c * ((2 : Rat) ^ j) ^ e)).foldl (· + ·) 0 = 0 := by
    intro j hj
    rw [rat_foldl_add_eq_sum]
    exact hzero j hj
  have hall_zero : ∀ p ∈ g.terms, p.2 = 0 :=
    vandermonde_list_eq_zero_of_le g.terms m hsp g.support_nodup hsys
  have hnil : g.terms = [] := by
    cases hterms : g.terms with
    | nil => rfl
    | cons p rest =>
      exfalso
      have hmem : p ∈ g.terms := by rw [hterms]; exact List.mem_cons_self ..
      exact g.nonzero p hmem (hall_zero p hmem)
  exact (UniPoly.sparsity_eq_zero_iff g).mp (by simp [UniPoly.sparsity, hnil])

/-- **T09 (Univariate sparse PIT equivalence)**:
an `m`-sparse `UniPoly` is identically zero iff it vanishes on `uniTestPoints m`. -/
theorem uni_sparse_pit_iff (g : UniPoly) (m : Nat) (hsp : g.sparsity ≤ m) :
    g = 0 ↔ ∀ t ∈ uniTestPoints m, g.eval t = 0 := by
  constructor
  · intro hg t _
    rw [hg, UniPoly.eval_zero]
  · intro hall
    apply uni_sparse_pit_complete g m hsp
    intro j hj
    exact hall ((2 : Rat) ^ j) (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)

/-- **T09 (Univariate witness existence)**:
every nonzero `m`-sparse `UniPoly` is nonzero at some `2^j` with `j < m`. -/
theorem exists_uni_witness (g : UniPoly) (m : Nat)
    (hsp : g.sparsity ≤ m) (hne : g ≠ 0) :
    ∃ j : Nat, j < m ∧ g.eval ((2 : Rat) ^ j) ≠ 0 := by
  apply exists_lt_of_not_forall_lt (fun j => g.eval ((2 : Rat) ^ j) = 0) m
  intro hall
  exact hne (uni_sparse_pit_complete g m hsp hall)

/-! ## Section 2: Elementary `Rat` Sign Lemmas -/

private theorem rat_sign_cases {a : Rat} (ha : a ≠ 0) : 0 < a ∨ a < 0 := by
  by_cases h1 : 0 < a
  · exact Or.inl h1
  · right
    grind

private theorem rat_mul_self_pos {a : Rat} (ha : a ≠ 0) : 0 < a * a := by
  rcases rat_sign_cases ha with hpos | hneg
  · exact Rat.mul_pos hpos hpos
  · have hnp : 0 < -a := by grind
    have hmul : 0 < (-a) * (-a) := Rat.mul_pos hnp hnp
    have heq : (-a) * (-a) = a * a := by grind
    rwa [heq] at hmul

private theorem rat_mul_neg_of_pos_neg {a b : Rat} (ha : 0 < a) (hb : b < 0) : a * b < 0 := by
  have hnb : 0 < -b := by grind
  have hpos : 0 < a * (-b) := Rat.mul_pos ha hnb
  have heq : a * (-b) = -(a * b) := by grind
  rw [heq] at hpos
  grind

private theorem rat_mul_neg_of_neg_pos {a b : Rat} (ha : a < 0) (hb : 0 < b) : a * b < 0 := by
  rw [Rat.mul_comm]
  exact rat_mul_neg_of_pos_neg hb ha

private theorem rat_mul_pos_of_neg_neg {a b : Rat} (ha : a < 0) (hb : b < 0) : 0 < a * b := by
  have hna : 0 < -a := by grind
  have hnb : 0 < -b := by grind
  have hpos : 0 < (-a) * (-b) := Rat.mul_pos hna hnb
  have heq : (-a) * (-b) = a * b := by grind
  rwa [heq] at hpos

private theorem rat_mul_lt_zero_iff (a b : Rat) :
    a * b < 0 ↔ (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b) := by
  constructor
  · intro hab
    have ha : a ≠ 0 := by
      intro h0; subst h0; rw [Rat.zero_mul] at hab; exact Rat.lt_irrefl hab
    have hb : b ≠ 0 := by
      intro h0; subst h0; rw [Rat.mul_zero] at hab; exact Rat.lt_irrefl hab
    rcases rat_sign_cases ha with ha' | ha' <;> rcases rat_sign_cases hb with hb' | hb'
    · exfalso; have := Rat.mul_pos ha' hb'; grind
    · exact Or.inl ⟨ha', hb'⟩
    · exact Or.inr ⟨ha', hb'⟩
    · exfalso; have := rat_mul_pos_of_neg_neg ha' hb'; grind
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact rat_mul_neg_of_pos_neg ha hb
    · exact rat_mul_neg_of_neg_pos ha hb

private theorem rat_mul_gt_zero_iff (a b : Rat) :
    0 < a * b ↔ (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0) := by
  constructor
  · intro hab
    have ha : a ≠ 0 := by
      intro h0; subst h0; rw [Rat.zero_mul] at hab; exact Rat.lt_irrefl hab
    have hb : b ≠ 0 := by
      intro h0; subst h0; rw [Rat.mul_zero] at hab; exact Rat.lt_irrefl hab
    rcases rat_sign_cases ha with ha' | ha' <;> rcases rat_sign_cases hb with hb' | hb'
    · exact Or.inl ⟨ha', hb'⟩
    · exfalso; have := rat_mul_neg_of_pos_neg ha' hb'; grind
    · exfalso; have := rat_mul_neg_of_neg_pos ha' hb'; grind
    · exact Or.inr ⟨ha', hb'⟩
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact Rat.mul_pos ha hb
    · exact rat_mul_pos_of_neg_neg ha hb

private theorem rat_same_sign_trans {a b c : Rat} (hab : 0 < a * b) (hbc : 0 < b * c) :
    0 < a * c := by
  rcases (rat_mul_gt_zero_iff a b).mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
  rcases (rat_mul_gt_zero_iff b c).mp hbc with ⟨hb', hc⟩ | ⟨hb', hc⟩
  · exact Rat.mul_pos ha hc
  · grind
  · grind
  · exact rat_mul_pos_of_neg_neg ha hc

private theorem rat_opp_sign_of_same_opp {a b c : Rat} (hab : 0 < a * b) (hbc : b * c < 0) :
    a * c < 0 := by
  rcases (rat_mul_gt_zero_iff a b).mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
  rcases (rat_mul_lt_zero_iff b c).mp hbc with ⟨hb', hc⟩ | ⟨hb', hc⟩
  · exact rat_mul_neg_of_pos_neg ha hc
  · grind
  · grind
  · exact rat_mul_neg_of_neg_pos ha hc

private theorem rat_opp_sign_of_opp_same {a b c : Rat} (hab : a * b < 0) (hbc : 0 < b * c) :
    a * c < 0 := by
  rw [Rat.mul_comm]
  rw [Rat.mul_comm b c] at hbc
  rw [Rat.mul_comm a b] at hab
  exact rat_opp_sign_of_same_opp hbc hab

private theorem rat_sign_triangle {a b c : Rat} (hb : b ≠ 0) (hac : a * c < 0) :
    a * b < 0 ∨ b * c < 0 := by
  rcases (rat_mul_lt_zero_iff a c).mp hac with ⟨ha, hc⟩ | ⟨ha, hc⟩ <;>
  rcases rat_sign_cases hb with hb' | hb'
  · exact Or.inr (rat_mul_neg_of_pos_neg hb' hc)
  · exact Or.inl (rat_mul_neg_of_pos_neg ha hb')
  · exact Or.inl (rat_mul_neg_of_neg_pos ha hb')
  · exact Or.inr (rat_mul_neg_of_neg_pos hb' hc)

private theorem rat_ne_zero_of_mul_pos {a b : Rat} (h : 0 < a * b) : a ≠ 0 := by
  intro ha
  subst ha
  rw [Rat.zero_mul] at h
  exact Rat.lt_irrefl h

private theorem rat_ne_zero_of_mul_neg {a b : Rat} (h : a * b < 0) : a ≠ 0 := by
  intro ha
  subst ha
  rw [Rat.zero_mul] at h
  exact Rat.lt_irrefl h

/-! ## Section 3: Sign Variations and Subsequence Monotonicity -/

/-- Number of adjacent sign changes `(a * b < 0)` in a list of rationals. -/
def countAdjSignChanges : List Rat → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if a * b < 0 then 1 else 0) + countAdjSignChanges (b :: rest)

/-- Number of sign variations in the nonzero entries of `coeffs`. -/
def signVariations (coeffs : List Rat) : Nat :=
  countAdjSignChanges (coeffs.filter (fun c => decide (c ≠ 0)))

/-- Number of sign variations in the nonzero coefficients of a canonical `UniPoly`
(ordered by increasing exponent). -/
def _root_.VerifiedDifferentialTesting.UniPoly.signVariations (p : UniPoly) : Nat :=
  VerifiedDifferentialTesting.HittingSet.signVariations (p.terms.map Prod.snd)

private theorem filter_ne_zero_eq_self (cs : List Rat) (hnz : ∀ c ∈ cs, c ≠ 0) :
    cs.filter (fun c => decide (c ≠ 0)) = cs := by
  induction cs with
  | nil => rfl
  | cons a rest ih =>
    have ha : a ≠ 0 := hnz a (List.mem_cons_self ..)
    have hrest : ∀ c ∈ rest, c ≠ 0 := fun c hc => hnz c (List.mem_cons_of_mem a hc)
    rw [List.filter_cons, decide_eq_true ha]
    simp only [↓reduceIte]
    rw [ih hrest]

private theorem countAdjSignChanges_le_pred_length (cs : List Rat) (hne : cs ≠ []) :
    countAdjSignChanges cs + 1 ≤ cs.length := by
  match cs with
  | [] => exact absurd rfl hne
  | [_] => simp [countAdjSignChanges]
  | a :: b :: rest =>
    have hih := countAdjSignChanges_le_pred_length (b :: rest) (List.cons_ne_nil _ _)
    simp only [countAdjSignChanges, List.length_cons] at hih ⊢
    split <;> omega

/-- Elementary upper bound: for any nonempty list of nonzero rationals,
`signVariations cs + 1 ≤ cs.length`. -/
theorem signVariations_le_pred_length :
    ∀ cs : List Rat, (∀ c ∈ cs, c ≠ 0) → cs ≠ [] → signVariations cs + 1 ≤ cs.length := by
  intro cs hnz hne
  unfold signVariations
  rw [filter_ne_zero_eq_self cs hnz]
  exact countAdjSignChanges_le_pred_length cs hne

/-- For any nonzero `UniPoly`, `p.signVariations + 1 ≤ p.sparsity`. -/
theorem uniPoly_signVariations_add_one_le_sparsity (p : UniPoly) (hp : p ≠ 0) :
    p.signVariations + 1 ≤ p.sparsity := by
  have hnz : ∀ c ∈ p.terms.map Prod.snd, c ≠ 0 := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨q, hq, rfl⟩
    exact p.nonzero q hq
  have hne : p.terms.map Prod.snd ≠ [] := by
    intro hnil
    have hterms : p.terms = [] := List.map_eq_nil_iff.mp hnil
    exact hp ((UniPoly.sparsity_eq_zero_iff p).mp (by simp [UniPoly.sparsity, hterms]))
  have h := signVariations_le_pred_length (p.terms.map Prod.snd) hnz hne
  simpa [UniPoly.signVariations, UniPoly.sparsity] using h

private theorem countAdjSignChanges_tail_le (a : Rat) (l : List Rat) :
    countAdjSignChanges l ≤ countAdjSignChanges (a :: l) := by
  cases l with
  | nil => simp [countAdjSignChanges]
  | cons b rest =>
    simp only [countAdjSignChanges]
    omega

private theorem countAdjSignChanges_le_insert_between (x : Rat) (u : List Rat) (y : Rat) (v : List Rat)
    (hu : ∀ z ∈ u, z ≠ 0) :
    (if x * y < 0 then 1 else 0) + countAdjSignChanges (y :: v) ≤
      countAdjSignChanges (x :: (u ++ y :: v)) := by
  induction u generalizing x with
  | nil =>
    simp [countAdjSignChanges]
  | cons z u' ih =>
    have hz : z ≠ 0 := hu z (List.mem_cons_self ..)
    have hu' : ∀ w ∈ u', w ≠ 0 := fun w hw => hu w (List.mem_cons_of_mem z hw)
    have hih := ih z hu'
    simp only [List.cons_append, countAdjSignChanges]
    have htri : (if x * y < 0 then 1 else 0) ≤
        (if x * z < 0 then 1 else 0) + (if z * y < 0 then 1 else 0) := by
      by_cases hxy : x * y < 0
      · rcases rat_sign_triangle hz hxy with hxz | hzy
        · simp [hxy, hxz]
        · simp [hxy, hzy]
      · simp [hxy]
    omega

private theorem sublist_cons_split {α : Type} {y : α} {ys xs : List α}
    (h : List.Sublist (y :: ys) xs) :
    ∃ u v, xs = u ++ y :: v ∧ List.Sublist ys v := by
  induction xs with
  | nil => cases h
  | cons a rest ih =>
    cases h with
    | cons _ h' =>
      rcases ih h' with ⟨u, v, hrest, hsub⟩
      exact ⟨a :: u, v, by simp [hrest], hsub⟩
    | cons_cons _ h' =>
      exact ⟨[], rest, rfl, h'⟩

private theorem countAdjSignChanges_sublist {ys xs : List Rat}
    (hsub : List.Sublist ys xs) (hnz : ∀ x ∈ xs, x ≠ 0) :
    countAdjSignChanges ys ≤ countAdjSignChanges xs := by
  induction ys generalizing xs with
  | nil => exact Nat.zero_le _
  | cons y ys' ih =>
    cases ys' with
    | nil => simp [countAdjSignChanges]
    | cons z zs =>
      rcases sublist_cons_split hsub with ⟨u₁, v₁, rfl, hsub₁⟩
      rcases sublist_cons_split hsub₁ with ⟨u₂, v₂, rfl, hsub₂⟩
      have hnz_v₁ : ∀ x ∈ y :: (u₂ ++ z :: v₂), x ≠ 0 :=
        fun x hx => hnz x (List.mem_append.mpr (Or.inr hx))
      have hnz_u₂ : ∀ x ∈ u₂, x ≠ 0 :=
        fun x hx => hnz_v₁ x (List.mem_cons_of_mem y (List.mem_append.mpr (Or.inl hx)))
      have hnz_zv₂ : ∀ x ∈ z :: v₂, x ≠ 0 :=
        fun x hx => hnz_v₁ x (List.mem_cons_of_mem y (List.mem_append.mpr (Or.inr hx)))
      have hih : countAdjSignChanges (z :: zs) ≤ countAdjSignChanges (z :: v₂) :=
        ih (List.Sublist.cons_cons z hsub₂) hnz_zv₂
      have hmid : (if y * z < 0 then 1 else 0) + countAdjSignChanges (z :: v₂) ≤
          countAdjSignChanges (y :: (u₂ ++ z :: v₂)) :=
        countAdjSignChanges_le_insert_between y u₂ z v₂ hnz_u₂
      have hpref : ∀ (w l : List Rat), countAdjSignChanges l ≤ countAdjSignChanges (w ++ l) := by
        intro w l
        induction w with
        | nil => exact Nat.le_refl _
        | cons a ws ihw =>
          exact Nat.le_trans ihw (countAdjSignChanges_tail_le a (ws ++ l))
      have hhead := hpref u₁ (y :: (u₂ ++ z :: v₂))
      simp only [countAdjSignChanges]
      omega

private theorem sublist_range'_of_pairwise_lt (idxs : List Nat) (a k : Nat)
    (hpw : idxs.Pairwise (· < ·)) (hbounds : ∀ i ∈ idxs, a ≤ i ∧ i < a + k) :
    List.Sublist idxs (List.range' a k) := by
  induction k generalizing a idxs with
  | zero =>
    cases idxs with
    | nil => exact List.Sublist.slnil
    | cons i _ =>
      have := hbounds i (List.mem_cons_self ..)
      omega
  | succ k ih =>
    rw [List.range'_succ]
    cases idxs with
    | nil => exact List.nil_sublist _
    | cons i rest =>
      rw [List.pairwise_cons] at hpw
      have hi := hbounds i (List.mem_cons_self ..)
      by_cases heq : i = a
      · subst heq
        apply List.Sublist.cons_cons
        apply ih rest (i + 1) hpw.2
        intro j hj
        have hjb := hbounds j (List.mem_cons_of_mem i hj)
        have hlt := hpw.1 j hj
        omega
      · apply List.Sublist.cons
        apply ih (i :: rest) (a + 1) (List.pairwise_cons.mpr hpw)
        intro j hj
        have hjb := hbounds j hj
        rcases List.mem_cons.mp hj with rfl | hj'
        · omega
        · have hlt := hpw.1 j hj'
          omega

private theorem countAdjSignChanges_le_signVariations_range (f : Nat → Rat) (N : Nat)
    (idxs : List Nat) (hpw : idxs.Pairwise (· < ·))
    (hbounds : ∀ i ∈ idxs, i < N) (hnz : ∀ i ∈ idxs, f i ≠ 0) :
    countAdjSignChanges (idxs.map f) ≤ signVariations ((List.range N).map f) := by
  have hsub_idx : List.Sublist idxs (List.range N) := by
    rw [List.range_eq_range']
    exact sublist_range'_of_pairwise_lt idxs 0 N hpw (fun i hi => ⟨Nat.zero_le i, by
      have := hbounds i hi; omega⟩)
  have hsub_map : List.Sublist (idxs.map f) ((List.range N).map f) := hsub_idx.map f
  have hsub_filt :
      List.Sublist ((idxs.map f).filter (fun c => decide (c ≠ 0)))
        (((List.range N).map f).filter (fun c => decide (c ≠ 0))) :=
    hsub_map.filter _
  have hid_filt : (idxs.map f).filter (fun c => decide (c ≠ 0)) = idxs.map f := by
    apply filter_ne_zero_eq_self
    intro c hc
    rcases List.mem_map.mp hc with ⟨i, hi, rfl⟩
    exact hnz i hi
  rw [hid_filt] at hsub_filt
  unfold signVariations
  apply countAdjSignChanges_sublist hsub_filt
  intro x hx
  have hdec := (List.mem_filter.mp hx).2
  exact of_decide_eq_true hdec

/-! ## Section 4: Dense-vs-Sparse Equivalence for `UniPoly.signVariations` -/

private theorem dense_filter_eq_sparse_aux (ts : List (Nat × Rat)) (a k : Nat)
    (hs : ts.Pairwise (fun x y => x.1 < y.1))
    (hnz : ∀ t ∈ ts, t.2 ≠ 0)
    (hbounds : ∀ t ∈ ts, a ≤ t.1 ∧ t.1 < a + k) :
    ((List.range' a k).map (SparseAssoc.lookup ts)).filter (fun c => decide (c ≠ 0)) =
      ts.map Prod.snd := by
  induction k generalizing a ts with
  | zero =>
    cases ts with
    | nil => rfl
    | cons t _ =>
      have := hbounds t (List.mem_cons_self ..)
      omega
  | succ k ih =>
    rw [List.range'_succ, List.map_cons, List.filter_cons]
    cases ts with
    | nil =>
      simp only [SparseAssoc.lookup_nil, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      exact ih [] (a + 1) List.Pairwise.nil (fun _ h => by cases h) (fun _ h => by cases h)
    | cons hd rest =>
      rcases hd with ⟨e, c⟩
      rw [List.pairwise_cons] at hs
      have hc : c ≠ 0 := hnz (e, c) (List.mem_cons_self ..)
      have hnz_rest : ∀ t ∈ rest, t.2 ≠ 0 := fun t ht => hnz t (List.mem_cons_of_mem _ ht)
      have he := hbounds (e, c) (List.mem_cons_self ..)
      by_cases hea : e = a
      · subst hea
        have hlook_a : SparseAssoc.lookup ((e, c) :: rest) e = c := by
          simp [SparseAssoc.lookup]
        rw [hlook_a, decide_eq_true hc]
        simp only [↓reduceIte, List.map_cons]
        congr 1
        have hmap_eq :
            (List.range' (e + 1) k).map (SparseAssoc.lookup ((e, c) :: rest)) =
              (List.range' (e + 1) k).map (SparseAssoc.lookup rest) := by
          apply List.map_congr_left
          intro x hx
          have hxr := List.mem_range'.mp hx
          have hne : e ≠ x := by omega
          simp [SparseAssoc.lookup, hne]
        rw [hmap_eq]
        apply ih rest (e + 1) hs.2 hnz_rest
        intro t ht
        have htb := hbounds t (List.mem_cons_of_mem _ ht)
        have hlt := hs.1 t ht
        omega
      · have hlt_ae : a < e := by omega
        have hlook_a : SparseAssoc.lookup ((e, c) :: rest) a = 0 :=
          SparseAssoc.lookup_eq_zero_of_lt_head (List.pairwise_cons.mpr hs) hlt_ae
        rw [hlook_a]
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        apply ih ((e, c) :: rest) (a + 1) (List.pairwise_cons.mpr hs) hnz
        intro t ht
        have htb := hbounds t ht
        rcases List.mem_cons.mp ht with rfl | ht'
        · omega
        · have hlt := hs.1 t ht'
          omega

/-- Sparse `p.signVariations` equals `signVariations` on the dense coefficient vector
`[p.coeff 0, ..., p.coeff (N - 1)]` whenever all exponents in `p.support` are `< N`. -/
theorem uniPoly_signVariations_eq_dense (p : UniPoly) (N : Nat)
    (hN : ∀ e ∈ p.support, e < N) :
    p.signVariations = signVariations ((List.range N).map p.coeff) := by
  unfold UniPoly.signVariations signVariations
  have hnz_terms : ∀ c ∈ p.terms.map Prod.snd, c ≠ 0 := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨q, hq, rfl⟩
    exact p.nonzero q hq
  rw [filter_ne_zero_eq_self (p.terms.map Prod.snd) hnz_terms]
  have hdense :
      ((List.range N).map p.coeff).filter (fun c => decide (c ≠ 0)) = p.terms.map Prod.snd := by
    rw [List.range_eq_range']
    apply dense_filter_eq_sparse_aux p.terms 0 N p.sorted p.nonzero
    intro t ht
    refine ⟨Nat.zero_le t.1, ?_⟩
    have hmem : t.1 ∈ p.support := List.mem_map.mpr ⟨t, ht, rfl⟩
    have hlt := hN t.1 hmem
    omega
  rw [hdense]

/-! ## Section 5: Purely Algebraic Sign-Variation Step Lemma (Descartes Core) -/

private theorem coeff_X_mul_zero (q : UniPoly) : (UniPoly.X * q).coeff 0 = 0 := by
  change SparseAssoc.lookup (SparseAssoc.mulList UniPoly.X.terms q.terms) 0 = 0
  rw [SparseAssoc.lookup_mulList UniPoly.X.terms q.sorted 0]
  apply rat_sum_map_eq_zero
  intro a ha
  have h1 : a.1 = 1 := by
    have hne : (1 : Rat) ≠ 0 := by decide
    simp only [UniPoly.X, UniPoly.monomial, SparseAssoc.singleton, hne, ↓reduceIte,
      List.mem_singleton] at ha
    rw [ha]
  apply rat_sum_map_eq_zero
  intro b _
  have hne0 : a.1 + b.1 ≠ 0 := by omega
  change (if a.1 + b.1 = 0 then a.2 * b.2 else 0) = 0
  simp only [hne0, ↓reduceIte]

private theorem coeff_X_mul_succ (q : UniPoly) (i : Nat) :
    (UniPoly.X * q).coeff (i + 1) = q.coeff i := by
  change SparseAssoc.lookup (SparseAssoc.mulList UniPoly.X.terms q.terms) (i + 1) =
    SparseAssoc.lookup q.terms i
  have hX : UniPoly.X.terms = [(1, 1)] := by
    have hne : (1 : Rat) ≠ 0 := by decide
    simp [UniPoly.X, UniPoly.monomial, SparseAssoc.singleton, hne]
  rw [hX]
  simp only [SparseAssoc.mulList, SparseAssoc.mergeAdd_nil_right]
  have hne : (1 : Rat) ≠ 0 := by decide
  simp only [SparseAssoc.mulTerm, hne, ↓reduceIte]
  induction q.terms with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨e, c⟩
    simp only [List.map_cons, SparseAssoc.lookup]
    rw [Rat.one_mul]
    by_cases hei : e = i
    · subst hei
      have h1 : (1 : Nat) + e = e + 1 := Nat.add_comm 1 e
      change (if (1 : Nat) + e = e + 1 then c else _) = if e = e then c else _
      simp only [h1, ↓reduceIte]
    · have h1 : (1 : Nat) + e ≠ i + 1 := by omega
      change (if (1 : Nat) + e = i + 1 then c else _) = if e = i then c else _
      simp only [h1, hei, ↓reduceIte]
      exact ih

private theorem coeff_X_sub_const_mul_zero (q : UniPoly) (r : Rat) :
    ((UniPoly.X - UniPoly.const r) * q).coeff 0 = -r * q.coeff 0 := by
  rw [UniPoly.sub_mul, UniPoly.coeff_sub, coeff_X_mul_zero,
    ← UniPoly.scale_eq_const_mul, UniPoly.coeff_scale]
  grind

private theorem coeff_X_sub_const_mul_succ (q : UniPoly) (r : Rat) (i : Nat) :
    ((UniPoly.X - UniPoly.const r) * q).coeff (i + 1) = q.coeff i - r * q.coeff (i + 1) := by
  rw [UniPoly.sub_mul, UniPoly.coeff_sub, coeff_X_mul_succ,
    ← UniPoly.scale_eq_const_mul, UniPoly.coeff_scale]

/-- Canonical sequence of indices `e + 1` in `p = (X - const r) * q` witnessing the sign
of each constant-sign run in `q.terms` (one index at the end of every constant-sign run). -/
private def signChangeIndices : List (Nat × Rat) → List Nat
  | [] => []
  | [(e, _)] => [e + 1]
  | (e₁, c₁) :: (e₂, c₂) :: rest =>
    if c₁ * c₂ < 0 then
      (e₁ + 1) :: signChangeIndices ((e₂, c₂) :: rest)
    else
      signChangeIndices ((e₂, c₂) :: rest)

private theorem mem_signChangeIndices_exists (ts : List (Nat × Rat)) :
    ∀ i ∈ signChangeIndices ts, ∃ e c, (e, c) ∈ ts ∧ i = e + 1 := by
  match ts with
  | [] => intro _ h; cases h
  | [(e, c)] =>
    intro i hi
    simp only [signChangeIndices, List.mem_singleton] at hi
    exact ⟨e, c, List.mem_singleton.mpr rfl, hi⟩
  | (e₁, c₁) :: (e₂, c₂) :: rest =>
    intro i hi
    simp only [signChangeIndices] at hi
    split at hi
    · rcases List.mem_cons.mp hi with rfl | hi'
      · exact ⟨e₁, c₁, List.mem_cons_self .., rfl⟩
      · rcases mem_signChangeIndices_exists ((e₂, c₂) :: rest) i hi' with ⟨e, c, hmem, rfl⟩
        exact ⟨e, c, List.mem_cons_of_mem _ hmem, rfl⟩
    · rcases mem_signChangeIndices_exists ((e₂, c₂) :: rest) i hi with ⟨e, c, hmem, rfl⟩
      exact ⟨e, c, List.mem_cons_of_mem _ hmem, rfl⟩

private theorem signChangeIndices_pairwise_lt (ts : List (Nat × Rat))
    (hs : ts.Pairwise (fun a b => a.1 < b.1)) :
    (signChangeIndices ts).Pairwise (· < ·) := by
  match ts with
  | [] => exact List.Pairwise.nil
  | [(_, _)] => simp [signChangeIndices]
  | (e₁, c₁) :: (e₂, c₂) :: rest =>
    rw [List.pairwise_cons] at hs
    simp only [signChangeIndices]
    split
    · rw [List.pairwise_cons]
      refine ⟨?_, signChangeIndices_pairwise_lt ((e₂, c₂) :: rest) hs.2⟩
      intro j hj
      rcases mem_signChangeIndices_exists ((e₂, c₂) :: rest) j hj with ⟨e, c, hmem, rfl⟩
      have hlt : e₁ < e := hs.1 (e, c) hmem
      omega
    · exact signChangeIndices_pairwise_lt ((e₂, c₂) :: rest) hs.2

private theorem coeff_gap_last (q : UniPoly) (pref : List (Nat × Rat)) (e : Nat) (c : Rat)
    (hsplit : q.terms = pref ++ [(e, c)]) :
    q.coeff e = c ∧ q.coeff (e + 1) = 0 := by
  have hmem : (e, c) ∈ q.terms := by rw [hsplit]; simp
  have hce : q.coeff e = c := SparseAssoc.lookup_mem_of_sorted q.sorted hmem
  refine ⟨hce, ?_⟩
  apply SparseAssoc.lookup_eq_zero_of_forall_ne
  intro t ht heq
  have hs := q.sorted
  rw [hsplit, List.pairwise_append] at hs
  rw [hsplit, List.mem_append, List.mem_singleton] at ht
  rcases ht with hpref | rfl
  · have hlt : t.1 < e := hs.2.2 t hpref (e, c) (List.mem_singleton.mpr rfl)
    omega
  · omega

private theorem coeff_gap_adj (q : UniPoly) (pref : List (Nat × Rat))
    (e₁ : Nat) (c₁ : Rat) (e₂ : Nat) (c₂ : Rat) (rest : List (Nat × Rat))
    (hsplit : q.terms = pref ++ (e₁, c₁) :: (e₂, c₂) :: rest) :
    q.coeff e₁ = c₁ ∧ (q.coeff (e₁ + 1) = 0 ∨ q.coeff (e₁ + 1) = c₂) := by
  have hmem₁ : (e₁, c₁) ∈ q.terms := by rw [hsplit]; simp
  have hmem₂ : (e₂, c₂) ∈ q.terms := by rw [hsplit]; simp
  have hce₁ : q.coeff e₁ = c₁ := SparseAssoc.lookup_mem_of_sorted q.sorted hmem₁
  refine ⟨hce₁, ?_⟩
  by_cases hadj : e₁ + 1 = e₂
  · right
    rw [hadj]
    exact SparseAssoc.lookup_mem_of_sorted q.sorted hmem₂
  · left
    apply SparseAssoc.lookup_eq_zero_of_forall_ne
    intro t ht heq
    have hs := q.sorted
    rw [hsplit, List.pairwise_append] at hs
    have hs_tail := hs.2.1
    rw [List.pairwise_cons] at hs_tail
    have h12 : e₁ < e₂ := hs_tail.1 (e₂, c₂) (List.mem_cons_self ..)
    have hs_tail2 := hs_tail.2
    rw [List.pairwise_cons] at hs_tail2
    rw [hsplit, List.mem_append] at ht
    rcases ht with hpref | htail
    · have hlt : t.1 < e₁ := hs.2.2 t hpref (e₁, c₁) (List.mem_cons_self ..)
      omega
    · rcases List.mem_cons.mp htail with rfl | htail2
      · omega
      · rcases List.mem_cons.mp htail2 with rfl | hrest
        · exact hadj heq.symm
        · have hlt : e₂ < t.1 := hs_tail2.1 t hrest
          omega

private theorem signChangeIndices_spec (q : UniPoly) (r : Rat) (hr : 0 < r) :
    ∀ (ts : List (Nat × Rat)),
      (∃ pref, q.terms = pref ++ ts) →
      ∀ (e : Nat) (c : Rat) (rest : List (Nat × Rat)),
        ts = (e, c) :: rest →
        let p := (UniPoly.X - UniPoly.const r) * q
        (∃ h tl, signChangeIndices ts = h :: tl ∧ 0 < p.coeff h * c) ∧
        (∀ i ∈ signChangeIndices ts, p.coeff i ≠ 0) ∧
        countAdjSignChanges ((signChangeIndices ts).map p.coeff) =
          countAdjSignChanges (ts.map Prod.snd) := by
  intro ts
  match ts with
  | [] =>
    intro _ _ _ _ h; cases h
  | [(e₀, c₀)] =>
    rintro ⟨pref, hsplit⟩ e c rest heq
    cases heq
    intro p
    have hmem : (e₀, c₀) ∈ q.terms := by rw [hsplit]; simp
    have hc : c₀ ≠ 0 := q.nonzero (e₀, c₀) hmem
    have ⟨hce, hcnext⟩ := coeff_gap_last q pref e₀ c₀ hsplit
    have hpe1 : p.coeff (e₀ + 1) = c₀ := by
      dsimp only [p]
      rw [coeff_X_sub_const_mul_succ, hce, hcnext]
      grind
    have hpos : 0 < p.coeff (e₀ + 1) * c₀ := by
      rw [hpe1]
      exact rat_mul_self_pos hc
    refine ⟨⟨e₀ + 1, [], rfl, hpos⟩, ?_, ?_⟩
    · intro i hi
      simp only [signChangeIndices, List.mem_singleton] at hi
      subst hi
      exact rat_ne_zero_of_mul_pos hpos
    · simp [signChangeIndices, countAdjSignChanges]
  | (e₁, c₁) :: (e₂, c₂) :: rest' =>
    rintro ⟨pref, hsplit⟩ e c rest heq
    cases heq
    intro p
    have hmem₁ : (e₁, c₁) ∈ q.terms := by rw [hsplit]; simp
    have hmem₂ : (e₂, c₂) ∈ q.terms := by rw [hsplit]; simp
    have hc₁ : c₁ ≠ 0 := q.nonzero (e₁, c₁) hmem₁
    have hc₂ : c₂ ≠ 0 := q.nonzero (e₂, c₂) hmem₂
    have hsplit_tail : ∃ pref', q.terms = pref' ++ (e₂, c₂) :: rest' :=
      ⟨pref ++ [(e₁, c₁)], by rw [hsplit]; simp⟩
    have hih := signChangeIndices_spec q r hr ((e₂, c₂) :: rest') hsplit_tail e₂ c₂ rest' rfl
    rcases hih with ⟨⟨h₂, tl₂, hidx₂, hpos₂⟩, hnz₂, hcnt₂⟩
    by_cases hchg : c₁ * c₂ < 0
    · have ⟨hce₁, hnext⟩ := coeff_gap_adj q pref e₁ c₁ e₂ c₂ rest' hsplit
      have hpos₁ : 0 < p.coeff (e₁ + 1) * c₁ := by
        have hpe₁ : p.coeff (e₁ + 1) = c₁ - r * q.coeff (e₁ + 1) := by
          dsimp only [p]
          rw [coeff_X_sub_const_mul_succ, hce₁]
        rw [hpe₁]
        rcases hnext with h0 | hc2eq
        · rw [h0]
          have heq' : (c₁ - r * 0) * c₁ = c₁ * c₁ := by grind
          rw [heq']
          exact rat_mul_self_pos hc₁
        · rw [hc2eq]
          have hsq : 0 < c₁ * c₁ := rat_mul_self_pos hc₁
          have hneg : 0 < -(c₁ * c₂) := by grind
          have hterm : 0 < r * (-(c₁ * c₂)) := Rat.mul_pos hr hneg
          have hrew : (c₁ - r * c₂) * c₁ = c₁ * c₁ + r * (-(c₁ * c₂)) := by grind
          rw [hrew]
          grind
      have hflip : p.coeff (e₁ + 1) * p.coeff h₂ < 0 := by
        have hstep1 : p.coeff (e₁ + 1) * c₂ < 0 := rat_opp_sign_of_same_opp hpos₁ hchg
        have hpos₂' : 0 < c₂ * p.coeff h₂ := by rwa [Rat.mul_comm] at hpos₂
        exact rat_opp_sign_of_opp_same hstep1 hpos₂'
      refine ⟨⟨e₁ + 1, signChangeIndices ((e₂, c₂) :: rest'), by simp [signChangeIndices, hchg], hpos₁⟩, ?_, ?_⟩
      · intro i hi
        simp only [signChangeIndices, hchg, ↓reduceIte, List.mem_cons] at hi
        rcases hi with rfl | hi'
        · exact rat_ne_zero_of_mul_pos hpos₁
        · exact hnz₂ i hi'
      · simp only [signChangeIndices, hchg, ↓reduceIte, hidx₂, List.map_cons, countAdjSignChanges]
        rw [hidx₂] at hcnt₂
        simp only [List.map_cons] at hcnt₂
        dsimp only [p] at hflip ⊢
        simp only [hflip, ↓reduceIte]
        rw [hcnt₂]
    · have hsame : 0 < c₁ * c₂ := by
        have hne : c₁ * c₂ ≠ 0 := by
          intro h0
          rcases Rat.mul_eq_zero.mp h0 with rfl | rfl
          · exact hc₁ rfl
          · exact hc₂ rfl
        rcases rat_sign_cases hne with hpos | hneg
        · exact hpos
        · exact absurd hneg hchg
      have hpos₁ : 0 < p.coeff h₂ * c₁ := by
        have hsame' : 0 < c₂ * c₁ := by rwa [Rat.mul_comm]
        exact rat_same_sign_trans hpos₂ hsame'
      refine ⟨⟨h₂, tl₂, by simp [signChangeIndices, hchg, hidx₂], hpos₁⟩, ?_, ?_⟩
      · intro i hi
        simp only [signChangeIndices, hchg, ↓reduceIte] at hi
        exact hnz₂ i hi
      · simp only [signChangeIndices, hchg, ↓reduceIte, List.map_cons, countAdjSignChanges]
        dsimp only [p]
        rw [hcnt₂]
        simp

/-- **Purely Algebraic Sign-Variation Step Lemma (Descartes' Rule Core)**:
multiplying any nonzero `q : UniPoly` by `(X - const r)` with `r > 0` strictly increases
the number of sign variations by at least `1`. -/
theorem signVariations_mul_X_sub_pos (q : UniPoly) (r : Rat)
    (hq : q ≠ 0) (hr : 0 < r) :
    q.signVariations + 1 ≤ ((UniPoly.X - UniPoly.const r) * q).signVariations := by
  let p := (UniPoly.X - UniPoly.const r) * q
  have hterms_ne : q.terms ≠ [] := by
    intro hnil
    exact hq ((UniPoly.sparsity_eq_zero_iff q).mp (by simp [UniPoly.sparsity, hnil]))
  cases hqt : q.terms with
  | nil => exact absurd hqt hterms_ne
  | cons hd rest =>
    rcases hd with ⟨e₀, c₀⟩
    have hmem₀ : (e₀, c₀) ∈ q.terms := by rw [hqt]; exact List.mem_cons_self ..
    have hc₀ : c₀ ≠ 0 := q.nonzero (e₀, c₀) hmem₀
    have hce₀ : q.coeff e₀ = c₀ := SparseAssoc.lookup_mem_of_sorted q.sorted hmem₀
    -- Show `p.coeff e₀ = -r * c₀`, hence `p.coeff e₀ * c₀ < 0`
    have hpe₀ : p.coeff e₀ = -r * c₀ := by
      cases e₀ with
      | zero =>
        dsimp only [p]
        rw [coeff_X_sub_const_mul_zero, hce₀]
      | succ j =>
        have hqj : q.coeff j = 0 := by
          have hs := q.sorted
          rw [hqt] at hs
          change SparseAssoc.lookup q.terms j = 0
          rw [hqt]
          exact SparseAssoc.lookup_eq_zero_of_lt_head hs (Nat.lt_succ_self j)
        dsimp only [p]
        rw [coeff_X_sub_const_mul_succ, hqj, hce₀]
        grind
    have hneg₀ : p.coeff e₀ * c₀ < 0 := by
      rw [hpe₀]
      have hsq : 0 < c₀ * c₀ := rat_mul_self_pos hc₀
      have hpos : 0 < r * (c₀ * c₀) := Rat.mul_pos hr hsq
      have heq : (-r * c₀) * c₀ = -(r * (c₀ * c₀)) := by grind
      rw [heq]
      grind
    -- Extract the run-end witness indices from `q.terms`
    have hspec := signChangeIndices_spec q r hr q.terms ⟨[], by simp⟩ e₀ c₀ rest hqt
    rcases hspec with ⟨⟨h, tl, hidx, hpos_h⟩, hnz_tail, hcnt_tail⟩
    let idxs : List Nat := e₀ :: signChangeIndices q.terms
    -- `idxs` is strictly increasing
    have hpw : idxs.Pairwise (· < ·) := by
      rw [List.pairwise_cons]
      refine ⟨?_, signChangeIndices_pairwise_lt q.terms q.sorted⟩
      intro j hj
      rcases mem_signChangeIndices_exists q.terms j hj with ⟨e, c, hmem, rfl⟩
      rw [hqt, List.mem_cons] at hmem
      rcases hmem with heq | hmem'
      · injection heq with he _
        omega
      · have hs := q.sorted
        rw [hqt, List.pairwise_cons] at hs
        have hlt : e₀ < e := hs.1 (e, c) hmem'
        omega
    -- All indices in `idxs` are `< q.natDegree + 2`
    have hbounds : ∀ i ∈ idxs, i < q.natDegree + 2 := by
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi'
      · have hm : i ∈ q.support := List.mem_map.mpr ⟨(i, c₀), hmem₀, rfl⟩
        have hle := UniPoly.le_natDegree_of_mem_support hm
        omega
      · rcases mem_signChangeIndices_exists q.terms i hi' with ⟨e, c, hmem, rfl⟩
        have hm : e ∈ q.support := List.mem_map.mpr ⟨(e, c), hmem, rfl⟩
        have hle := UniPoly.le_natDegree_of_mem_support hm
        omega
    -- All `p.coeff i` for `i ∈ idxs` are nonzero
    have hnz : ∀ i ∈ idxs, p.coeff i ≠ 0 := by
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi'
      · exact rat_ne_zero_of_mul_neg hneg₀
      · exact hnz_tail i hi'
    -- Adjacent sign change between `e₀` and `h`
    have hflip₀ : p.coeff e₀ * p.coeff h < 0 := by
      have hpos_h' : 0 < c₀ * p.coeff h := by rwa [Rat.mul_comm] at hpos_h
      exact rat_opp_sign_of_opp_same hneg₀ hpos_h'
    -- Exact sign-change count on `idxs.map p.coeff`
    have hcount_idxs : countAdjSignChanges (idxs.map p.coeff) = q.signVariations + 1 := by
      have hq_sv : q.signVariations = countAdjSignChanges (q.terms.map Prod.snd) := by
        unfold UniPoly.signVariations signVariations
        rw [filter_ne_zero_eq_self]
        intro c hc
        rcases List.mem_map.mp hc with ⟨t, ht, rfl⟩
        exact q.nonzero t ht
      rw [hq_sv]
      dsimp only [idxs]
      rw [hidx] at hcnt_tail ⊢
      simp only [List.map_cons, countAdjSignChanges]
      dsimp only [p] at hflip₀ ⊢
      simp only [hflip₀, ↓reduceIte]
      simp only [List.map_cons] at hcnt_tail
      rw [hcnt_tail]
      omega
    -- Relate dense range `q.natDegree + 2` to `p.signVariations`
    have hp_bounds : ∀ e ∈ p.support, e < q.natDegree + 2 := by
      intro e he
      rcases UniPoly.support_mul_subset (UniPoly.X - UniPoly.const r) q e he with
        ⟨a, ha, b, hb, rfl⟩
      have ha_le : a ≤ 1 := by
        have h := UniPoly.le_natDegree_of_mem_support ha
        rwa [UniPoly.natDegree_X_sub_const] at h
      have hb_le : b ≤ q.natDegree := UniPoly.le_natDegree_of_mem_support hb
      omega
    have hdense := uniPoly_signVariations_eq_dense p (q.natDegree + 2) hp_bounds
    have hsub := countAdjSignChanges_le_signVariations_range p.coeff (q.natDegree + 2) idxs
      hpw hbounds hnz
    change q.signVariations + 1 ≤ p.signVariations
    rw [hdense, ← hcount_idxs]
    exact hsub

/-! ## Section 6: Descartes' Rule of Signs and Sparsity Positive-Root Bounds -/

/-- **Descartes' Rule of Signs (Positive Root Bound)**:
a nonzero `p : UniPoly` has at most `p.signVariations` distinct positive roots in `Rat`. -/
theorem card_pos_roots_le_signVariations (p : UniPoly) (rs : List Rat)
    (hp : p ≠ 0) (hnd : rs.Nodup) (hpos : ∀ r ∈ rs, 0 < r)
    (hroots : ∀ r ∈ rs, p.eval r = 0) :
    rs.length ≤ p.signVariations := by
  induction rs generalizing p with
  | nil => exact Nat.zero_le _
  | cons r rs' ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hrnot, hrs'⟩
    have hr_pos : 0 < r := hpos r (List.mem_cons_self ..)
    have hr_root : p.eval r = 0 := hroots r (List.mem_cons_self ..)
    have hfac : p = (UniPoly.X - UniPoly.const r) * p.divByLinear r :=
      UniPoly.eq_mul_divByLinear_of_eval_eq_zero hr_root
    let q := p.divByLinear r
    have hfac' : p = (UniPoly.X - UniPoly.const r) * q := hfac
    have hqne : q ≠ 0 := by
      intro hq0
      rw [hq0, UniPoly.mul_zero] at hfac'
      exact hp hfac'
    have hqroots : ∀ r' ∈ rs', q.eval r' = 0 := by
      intro r' hr'
      have hpr' : p.eval r' = 0 := hroots r' (List.mem_cons_of_mem r hr')
      rw [hfac', UniPoly.eval_mul, UniPoly.eval_sub, UniPoly.eval_X, UniPoly.eval_const] at hpr'
      rcases Rat.mul_eq_zero.mp hpr' with hdiff | hqr'
      · exfalso
        have heq : r' = r := by grind
        exact hrnot (heq ▸ hr')
      · exact hqr'
    have hih := ih q hqne hrs' (fun r' hr' => hpos r' (List.mem_cons_of_mem r hr')) hqroots
    have hstep := signVariations_mul_X_sub_pos q r hqne hr_pos
    rw [← hfac'] at hstep
    simp only [List.length_cons]
    omega

/-- **Sparsity Positive-Root Bound (Descartes Corollary)**:
a nonzero `p : UniPoly` has strictly fewer than `p.sparsity` distinct positive roots in `Rat`. -/
theorem card_pos_roots_lt_sparsity (p : UniPoly) (rs : List Rat)
    (hp : p ≠ 0) (hnd : rs.Nodup) (hpos : ∀ r ∈ rs, 0 < r)
    (hroots : ∀ r ∈ rs, p.eval r = 0) :
    rs.length < p.sparsity := by
  have h1 := card_pos_roots_le_signVariations p rs hp hnd hpos hroots
  have h2 := uniPoly_signVariations_add_one_le_sparsity p hp
  omega

/-! ## Section 7: Positive-Integer Hitting Lemmas (for P5) -/

/-- The first `m` positive integers `[1, 2, ..., m]` embedded in `Rat`. -/
def posNatPoints (m : Nat) : List Rat :=
  (List.range m).map (fun j => ((j + 1 : Nat) : Rat))

theorem posNatPoints_length (m : Nat) : (posNatPoints m).length = m := by
  simp [posNatPoints]

private theorem nodup_map_of_inj {α β : Type} (l : List α) (f : α → β)
    (hnd : l.Nodup) (hinj : ∀ {a b}, a ≠ b → f a ≠ f b) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hyx⟩
    have hxy : x ≠ y := fun h => hnd.1 (h ▸ hy)
    exact hinj hxy hyx.symm

theorem posNatPoints_nodup (m : Nat) : (posNatPoints m).Nodup := by
  unfold posNatPoints
  apply nodup_map_of_inj (List.range m) (fun j => ((j + 1 : Nat) : Rat)) List.nodup_range
  intro a b hab heq
  have hnat : a + 1 = b + 1 := Rat.natCast_inj.mp heq
  omega

theorem posNatPoints_pos (m : Nat) : ∀ t ∈ posNatPoints m, (0 : Rat) < t := by
  intro t ht
  rcases List.mem_map.mp ht with ⟨j, _, rfl⟩
  have h : ((0 : Nat) : Rat) < ((j + 1 : Nat) : Rat) :=
    Rat.natCast_lt_natCast.mpr (Nat.succ_pos j)
  simpa using h

/-- **Single-Polynomial Positive-Integer Witness**:
any nonzero `m`-sparse `UniPoly` is nonzero at some integer `t ∈ {1, ..., m}`. -/
theorem exists_pos_witness (p : UniPoly) (m : Nat)
    (hsp : p.sparsity ≤ m) (hne : p ≠ 0) :
    ∃ t ∈ posNatPoints m, p.eval t ≠ 0 := by
  apply exists_mem_of_not_forall_mem (posNatPoints m) (fun t => p.eval t = 0)
  intro hall
  have hlt := card_pos_roots_lt_sparsity p (posNatPoints m) hne
    (posNatPoints_nodup m) (posNatPoints_pos m) hall
  rw [posNatPoints_length] at hlt
  omega

private theorem sum_map_add_nat {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem le_sum_map_nat_of_mem {α : Type} {l : List α} {x : α} (f : α → Nat)
    (hx : x ∈ l) : f x ≤ (l.map f).sum := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · have := ih hx'
      omega

private theorem sum_map_le_mul_nat {α : Type} (l : List α) (f : α → Nat) (B : Nat)
    (h : ∀ x ∈ l, f x ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha := h a (List.mem_cons_self ..)
    have hrest := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

private theorem length_le_sum_filter_of_cover {α β : Type} (U : List α) (ps : List β)
    (pred : β → α → Bool) (hcov : ∀ u ∈ U, ∃ p ∈ ps, pred p u = true) :
    U.length ≤ (ps.map (fun p => (U.filter (pred p)).length)).sum := by
  induction U with
  | nil => exact Nat.zero_le _
  | cons u rest ih =>
    rcases hcov u (List.mem_cons_self ..) with ⟨p₀, hp₀, hpred₀⟩
    have hih := ih (fun v hv => hcov v (List.mem_cons_of_mem u hv))
    have hsplit :
        (ps.map (fun p => ((u :: rest).filter (pred p)).length)).sum =
          (ps.map (fun p => if pred p u = true then 1 else 0)).sum +
            (ps.map (fun p => (rest.filter (pred p)).length)).sum := by
      rw [← sum_map_add_nat]
      congr 1
      apply List.map_congr_left
      intro p _
      rw [List.filter_cons]
      cases pred p u <;> simp [Nat.add_comm]
    have hge1 : 1 ≤ (ps.map (fun p => if pred p u = true then 1 else 0)).sum := by
      have hle := le_sum_map_nat_of_mem (fun p => if pred p u = true then 1 else 0) hp₀
      simp only [hpred₀, ↓reduceIte] at hle
      exact hle
    rw [List.length_cons, hsplit]
    omega

/-- **Simultaneous Positive-Integer Non-Root Lemma (P5)**:
given a list `ps` of nonzero `s`-sparse univariate polynomials, there exists a positive integer
`u ∈ posNatPoints (ps.length * (s - 1) + 1)` that is simultaneously a non-root of every `p ∈ ps`. -/
theorem exists_simultaneous_pos_nonroot (ps : List UniPoly) (s : Nat)
    (hsp : ∀ p ∈ ps, p.sparsity ≤ s) (hne : ∀ p ∈ ps, p ≠ 0) :
    ∃ u ∈ posNatPoints (ps.length * (s - 1) + 1), ∀ p ∈ ps, p.eval u ≠ 0 := by
  let U := posNatPoints (ps.length * (s - 1) + 1)
  have hex : ∃ u ∈ U, ¬ (¬ ∀ p ∈ ps, p.eval u ≠ 0) := by
    apply exists_mem_of_not_forall_mem U (fun u => ¬ ∀ p ∈ ps, p.eval u ≠ 0)
    intro hall
    have hcov : ∀ u ∈ U, ∃ p ∈ ps, decide (p.eval u = 0) = true := by
      intro u hu
      have hnot : ¬ ∀ p ∈ ps, p.eval u ≠ 0 := hall u hu
      rcases exists_mem_of_not_forall_mem ps (fun p => p.eval u ≠ 0) hnot with ⟨p, hp, hpe⟩
      have heq : p.eval u = 0 := Decidable.byContradiction hpe
      exact ⟨p, hp, decide_eq_true heq⟩
    have hcover_bound := length_le_sum_filter_of_cover U ps (fun p u => decide (p.eval u = 0)) hcov
    have heach : ∀ p ∈ ps, (U.filter (fun u => decide (p.eval u = 0))).length ≤ s - 1 := by
      intro p hp
      let rs := U.filter (fun u => decide (p.eval u = 0))
      have hnd : rs.Nodup := (posNatPoints_nodup _).filter _
      have hpos : ∀ r ∈ rs, (0 : Rat) < r := fun r hr =>
        posNatPoints_pos _ r (List.mem_filter.mp hr).1
      have hroots : ∀ r ∈ rs, p.eval r = 0 := fun r hr =>
        of_decide_eq_true (List.mem_filter.mp hr).2
      have hlt := card_pos_roots_lt_sparsity p rs (hne p hp) hnd hpos hroots
      have hle := hsp p hp
      change rs.length ≤ s - 1
      omega
    have hsum_le :
        (ps.map (fun p => (U.filter (fun u => decide (p.eval u = 0))).length)).sum ≤
          ps.length * (s - 1) :=
      sum_map_le_mul_nat ps (fun p => (U.filter (fun u => decide (p.eval u = 0))).length) (s - 1) heach
    have hU_len : U.length = ps.length * (s - 1) + 1 := posNatPoints_length _
    omega
  rcases hex with ⟨u, hu, hnn⟩
  exact ⟨u, hu, Decidable.byContradiction hnn⟩

end VerifiedDifferentialTesting.HittingSet
