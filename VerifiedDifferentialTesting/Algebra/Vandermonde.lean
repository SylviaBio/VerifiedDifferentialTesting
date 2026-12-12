import Std
import Init.Data.Rat.Lemmas

/-!
# Vandermonde Invertibility and Finite Sums over `Rat` (Roadmap Task T08)

This module provides:
1. Finite sums (`finSum`) and products (`finProd`) over `Fin r` in `Rat`, along with
   algebraic manipulation lemmas and index-splitting helpers (`skipIdx`, `unskipIdx`, `finSum_split`).
2. Strict monotonicity and injectivity of `e ↦ (2 : Rat) ^ e`.
3. **T08 (Vandermonde kernel triviality)**:
   - `vandermonde_eq_zero_of_distinct`: direct elementary proof by induction on `r`.
   - `vandermonde_list_eq_zero`: list-based formulation on `List (Nat × Rat)` with distinct exponents
     evaluated at `2^0, 2^1, ..., 2^(r-1)`.
   - `vandermonde_list_eq_zero_of_le`: extended-size version when `ts.length ≤ m`.
   - `vandermondeProd` and `vandermondeProd_ne_zero`: explicit Vandermonde determinant product
     `∏_{i < k} (z_k - z_i)` and proof of non-vanishing for pairwise distinct points.

Zero external dependencies: pure Lean 4.36.0 (`Init` and `Std`).
-/

namespace VerifiedDifferentialTesting.Algebra

/-! ## Finite sums and products over `Fin r` -/

/-- Sum of `f : Fin r → Rat` over all indices `0, ..., r - 1`. -/
def finSum : {r : Nat} → (Fin r → Rat) → Rat
  | 0, _ => 0
  | r + 1, f => finSum (fun i : Fin r => f i.castSucc) + f (Fin.last r)

/-- Product of `f : Fin r → Rat` over all indices `0, ..., r - 1`. -/
def finProd : {r : Nat} → (Fin r → Rat) → Rat
  | 0, _ => 1
  | r + 1, f => finProd (fun i : Fin r => f i.castSucc) * f (Fin.last r)

@[simp]
theorem finSum_zero (f : Fin 0 → Rat) : finSum f = 0 := rfl

theorem finSum_succ {r : Nat} (f : Fin (r + 1) → Rat) :
    finSum f = finSum (fun i : Fin r => f i.castSucc) + f (Fin.last r) := rfl

@[simp]
theorem finProd_zero (f : Fin 0 → Rat) : finProd f = 1 := rfl

theorem finProd_succ {r : Nat} (f : Fin (r + 1) → Rat) :
    finProd f = finProd (fun i : Fin r => f i.castSucc) * f (Fin.last r) := rfl

theorem finSum_congr {r : Nat} {f g : Fin r → Rat} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [finSum_succ]
    rw [ih (fun i => h i.castSucc), h (Fin.last r)]

theorem finProd_congr {r : Nat} {f g : Fin r → Rat} (h : ∀ i, f i = g i) :
    finProd f = finProd g := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [finProd_succ]
    rw [ih (fun i => h i.castSucc), h (Fin.last r)]

theorem finSum_eq_zero {r : Nat} {f : Fin r → Rat} (h : ∀ i, f i = 0) :
    finSum f = 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [finSum_succ]
    rw [ih (fun i => h i.castSucc), h (Fin.last r), Rat.add_zero]

theorem finSum_const_zero (r : Nat) :
    finSum (fun _ : Fin r => (0 : Rat)) = 0 :=
  finSum_eq_zero (fun _ => rfl)

theorem finSum_add {r : Nat} (f g : Fin r → Rat) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction r with
  | zero => simp [finSum, Rat.add_zero]
  | succ r ih =>
    simp only [finSum_succ]
    rw [ih]
    grind

theorem finSum_neg {r : Nat} (f : Fin r → Rat) :
    finSum (fun i => -f i) = -finSum f := by
  induction r with
  | zero => simp [finSum]
  | succ r ih =>
    simp only [finSum_succ]
    rw [ih]
    grind

theorem finSum_sub {r : Nat} (f g : Fin r → Rat) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction r with
  | zero => simp [finSum, Rat.sub_self]
  | succ r ih =>
    simp only [finSum_succ]
    rw [ih]
    grind

theorem finSum_mul_left {r : Nat} (a : Rat) (f : Fin r → Rat) :
    finSum (fun i => a * f i) = a * finSum f := by
  induction r with
  | zero => simp [finSum]
  | succ r ih =>
    simp only [finSum_succ]
    rw [ih]
    grind

theorem finSum_mul_right {r : Nat} (f : Fin r → Rat) (a : Rat) :
    finSum (fun i => f i * a) = finSum f * a := by
  induction r with
  | zero => simp [finSum]
  | succ r ih =>
    simp only [finSum_succ]
    rw [ih]
    grind

theorem finSum_succ_head {r : Nat} (f : Fin (r + 1) → Rat) :
    finSum f = f ⟨0, Nat.zero_lt_succ r⟩ + finSum (fun i : Fin r => f i.succ) := by
  induction r with
  | zero =>
    simp only [finSum_succ, finSum_zero, Rat.zero_add, Rat.add_zero]
    rfl
  | succ r ih =>
    rw [finSum_succ]
    rw [ih (fun i : Fin (r + 1) => f i.castSucc)]
    have h0 : (⟨0, Nat.zero_lt_succ r⟩ : Fin (r + 1)).castSucc = ⟨0, Nat.zero_lt_succ (r + 1)⟩ := rfl
    rw [h0]
    rw [finSum_succ (fun i : Fin (r + 1) => f i.succ)]
    have hmid : finSum (fun i : Fin r => f i.succ.castSucc) =
        finSum (fun i : Fin r => f i.castSucc.succ) :=
      finSum_congr (fun i => by congr 1)
    have hlast : f (Fin.last (r + 1)) = f (Fin.last r).succ := by congr 1
    rw [hmid, hlast]
    grind

theorem finProd_ne_zero {r : Nat} {f : Fin r → Rat} (h : ∀ i, f i ≠ 0) :
    finProd f ≠ 0 := by
  induction r with
  | zero =>
    simp only [finProd_zero]
    decide
  | succ r ih =>
    simp only [finProd_succ]
    intro hmul
    rcases Rat.mul_eq_zero.mp hmul with h1 | h2
    · exact ih (fun i => h i.castSucc) h1
    · exact h (Fin.last r) h2

/-! ## Index skipping helpers for `Fin (q + 1)` -/

/-- Order-preserving injection `Fin q → Fin (q + 1)` skipping index `k`. -/
def skipIdx {q : Nat} (k : Fin (q + 1)) (j : Fin q) : Fin (q + 1) :=
  if h : j.1 < k.1 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩

theorem skipIdx_ne {q : Nat} (k : Fin (q + 1)) (j : Fin q) :
    skipIdx k j ≠ k := by
  intro heq
  unfold skipIdx at heq
  split at heq <;> simp [Fin.ext_iff] at heq <;> omega

/-- Left inverse of `skipIdx k` on indices distinct from `k`. -/
def unskipIdx {q : Nat} (k i : Fin (q + 1)) (hne : i ≠ k) : Fin q :=
  if h : i.1 < k.1 then ⟨i.1, by omega⟩ else ⟨i.1 - 1, by
    have : i.1 ≠ k.1 := fun heq => hne (Fin.ext heq)
    omega⟩

theorem unskipIdx_skipIdx {q : Nat} (k : Fin (q + 1)) (j : Fin q) :
    unskipIdx k (skipIdx k j) (skipIdx_ne k j) = j := by
  unfold unskipIdx skipIdx
  split
  · simp
  · rename_i hge
    have hnot : ¬ (j.1 + 1 < k.1) := by omega
    simp [hnot]

/-- Split `finSum` over `Fin (q + 1)` into the term at `k` plus the remaining `q` terms. -/
theorem finSum_split {q : Nat} (k : Fin (q + 1)) (f : Fin (q + 1) → Rat) :
    finSum f = f k + finSum (fun j : Fin q => f (skipIdx k j)) := by
  induction q with
  | zero =>
    have hk : k = Fin.last 0 := by
      apply Fin.ext
      omega
    subst hk
    simp only [finSum_succ, finSum_zero, Rat.zero_add, Rat.add_zero]
  | succ q ih =>
    by_cases hlast : k.1 = q + 1
    · have hk : k = Fin.last (q + 1) := Fin.ext hlast
      subst hk
      rw [finSum_succ]
      have hskip : ∀ j : Fin (q + 1), skipIdx (Fin.last (q + 1)) j = j.castSucc := by
        intro j
        apply Fin.ext
        unfold skipIdx
        simp
      have hcongr :
          finSum (fun j : Fin (q + 1) => f j.castSucc) =
          finSum (fun j : Fin (q + 1) => f (skipIdx (Fin.last (q + 1)) j)) :=
        finSum_congr (fun j => by rw [hskip j])
      rw [hcongr]
      grind
    · have hklt : k.1 < q + 1 := by omega
      let k' : Fin (q + 1) := ⟨k.1, hklt⟩
      have hk_eq : k = k'.castSucc := Fin.ext rfl
      rw [finSum_succ, ih k' (fun i => f i.castSucc)]
      rw [finSum_succ (fun j : Fin (q + 1) => f (skipIdx k j))]
      have hmid :
          finSum (fun j : Fin q => f (skipIdx k' j).castSucc) =
          finSum (fun j : Fin q => f (skipIdx k j.castSucc)) := by
        apply finSum_congr
        intro j
        congr 1
        apply Fin.ext
        unfold skipIdx
        simp only [Fin.val_castSucc, k']
        split <;> rfl
      have htail : skipIdx k (Fin.last q) = Fin.last (q + 1) := by
        apply Fin.ext
        unfold skipIdx
        have hnot : ¬ (q < k.1) := by omega
        simp [hnot]
      rw [hmid, htail, ← hk_eq]
      grind

/-! ## Connecting `List.foldl (· + ·)` with `finSum` -/

theorem foldl_add_shift (init : Rat) (l : List Rat) :
    l.foldl (· + ·) init = init + l.foldl (· + ·) 0 := by
  induction l generalizing init with
  | nil => simp [Rat.add_zero]
  | cons a tl ih =>
    simp only [List.foldl_cons, Rat.zero_add]
    rw [ih (init + a), ih a]
    grind

theorem foldl_add_eq_finSum (l : List Rat) :
    l.foldl (· + ·) 0 = finSum (fun i : Fin l.length => l[i.1]) := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.foldl_cons, Rat.zero_add]
    rw [foldl_add_shift a tl, ih]
    rw [finSum_succ_head]
    rfl

/-! ## Power identities and strict monotonicity of `(2 : Rat) ^ e` -/

theorem rat_pow_add (a : Rat) (m n : Nat) :
    a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp [Rat.pow_zero, Rat.mul_one]
  | succ n ih =>
    rw [← Nat.add_assoc, Rat.pow_succ, ih, Rat.pow_succ, Rat.mul_assoc]

theorem rat_pow_mul (a : Rat) (m n : Nat) :
    a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => simp [Rat.pow_zero]
  | succ n ih =>
    rw [Nat.mul_succ, rat_pow_add, ih, Rat.pow_succ]

theorem rat_pow_pow_comm (a : Rat) (m n : Nat) :
    (a ^ m) ^ n = (a ^ n) ^ m := by
  rw [← rat_pow_mul, Nat.mul_comm, rat_pow_mul]

/-- `(2 : Rat) ^ e > 0` for all `e : Nat`. -/
theorem two_pow_pos (e : Nat) : (0 : Rat) < (2 : Rat) ^ e := by
  induction e with
  | zero =>
    rw [Rat.pow_zero]
    decide
  | succ e ih =>
    rw [Rat.pow_succ]
    exact Rat.mul_pos ih (by decide)

theorem two_pow_lt_succ (e : Nat) : (2 : Rat) ^ e < (2 : Rat) ^ (e + 1) := by
  have hpos := two_pow_pos e
  have hpow : (2 : Rat) ^ (e + 1) = (2 : Rat) ^ e + (2 : Rat) ^ e := by
    rw [Rat.pow_succ]
    grind
  rw [hpow]
  grind

/-- Strict monotonicity of `e ↦ (2 : Rat) ^ e`. -/
theorem two_pow_strictMono {a b : Nat} (h : a < b) :
    (2 : Rat) ^ a < (2 : Rat) ^ b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases heq : a = b
    · subst heq
      exact two_pow_lt_succ a
    · have hlt : a < b := by omega
      have h1 := ih hlt
      have h2 := two_pow_lt_succ b
      grind

/-- Injectivity of `e ↦ (2 : Rat) ^ e` (T08 prerequisite: distinct exponents yield distinct bases). -/
theorem two_pow_injective {a b : Nat} (h : (2 : Rat) ^ a = (2 : Rat) ^ b) :
    a = b := by
  by_cases hlt : a < b
  · exfalso
    have hmono := two_pow_strictMono hlt
    rw [h] at hmono
    exact Rat.lt_irrefl hmono
  · by_cases hgt : b < a
    · exfalso
      have hmono := two_pow_strictMono hgt
      rw [h] at hmono
      exact Rat.lt_irrefl hmono
    · omega

/-! ## T08: Vandermonde kernel triviality -/

/-- **T08 (Vandermonde invertibility / kernel triviality)**:
If `z₀, ..., z_{r-1} ∈ Rat` are pairwise distinct and `∑_i c_i z_i^j = 0` for all `0 ≤ j < r`,
then `c_i = 0` for every `i`.

Proved directly by induction on `r` via the row elimination `eq_{j+1} - z_last * eq_j`. -/
theorem vandermonde_eq_zero_of_distinct
    {r : Nat} (z c : Fin r → Rat)
    (hdist : ∀ i k : Fin r, i ≠ k → z i ≠ z k)
    (hsys : ∀ j : Fin r, finSum (fun i => c i * (z i) ^ j.1) = 0) :
    ∀ i : Fin r, c i = 0 := by
  induction r with
  | zero =>
    intro i
    exact i.elim0
  | succ r ih =>
    let zLast : Rat := z (Fin.last r)
    let z' : Fin r → Rat := fun i => z i.castSucc
    let c' : Fin r → Rat := fun i => c i.castSucc * (z i.castSucc - zLast)
    have hdist' : ∀ i k : Fin r, i ≠ k → z' i ≠ z' k := by
      intro i k hik
      apply hdist i.castSucc k.castSucc
      intro hcast
      apply hik
      exact Fin.ext (by simpa using congrArg Fin.val hcast)
    have hsys' : ∀ j : Fin r, finSum (fun i => c' i * (z' i) ^ j.1) = 0 := by
      intro j
      have h1 := hsys j.succ
      have h0 := hsys j.castSucc
      have hdiff :
          finSum (fun i : Fin (r + 1) => c i * (z i) ^ (j.1 + 1)) -
          zLast * finSum (fun i : Fin (r + 1) => c i * (z i) ^ j.1) = 0 := by
        have h1' : finSum (fun i : Fin (r + 1) => c i * (z i) ^ (j.1 + 1)) = 0 := h1
        have h0' : finSum (fun i : Fin (r + 1) => c i * (z i) ^ j.1) = 0 := h0
        rw [h1', h0']
        grind
      rw [← finSum_mul_left, ← finSum_sub] at hdiff
      have hrewrite :
          finSum (fun i : Fin (r + 1) => c i * (z i) ^ (j.1 + 1) - zLast * (c i * (z i) ^ j.1)) =
          finSum (fun i : Fin (r + 1) => (c i * (z i - zLast)) * (z i) ^ j.1) := by
        apply finSum_congr
        intro i
        rw [Rat.pow_succ]
        grind
      rw [hrewrite, finSum_succ] at hdiff
      have hlast : (c (Fin.last r) * (z (Fin.last r) - zLast)) * (z (Fin.last r)) ^ j.1 = 0 := by
        change (c (Fin.last r) * (zLast - zLast)) * zLast ^ j.1 = 0
        grind
      rw [hlast, Rat.add_zero] at hdiff
      exact hdiff
    have hc' : ∀ i : Fin r, c' i = 0 := ih z' c' hdist' hsys'
    have hinit : ∀ i : Fin r, c i.castSucc = 0 := by
      intro i
      have hci := hc' i
      change c i.castSucc * (z i.castSucc - zLast) = 0 at hci
      rcases Rat.mul_eq_zero.mp hci with hcz | hzsub
      · exact hcz
      · exfalso
        have hne : z i.castSucc ≠ zLast := by
          apply hdist i.castSucc (Fin.last r)
          intro heq
          have hval := congrArg Fin.val heq
          simp at hval
          omega
        exact hne (by grind)
    have hlast_zero : c (Fin.last r) = 0 := by
      have h0 := hsys ⟨0, Nat.zero_lt_succ r⟩
      rw [finSum_succ] at h0
      have hsum0 : finSum (fun i : Fin r => c i.castSucc * (z i.castSucc) ^ 0) = 0 := by
        apply finSum_eq_zero
        intro i
        rw [hinit i, Rat.zero_mul]
      rw [hsum0, Rat.zero_add, Rat.pow_zero, Rat.mul_one] at h0
      exact h0
    intro i
    by_cases hlt : i.1 < r
    · have hi : i = (⟨i.1, hlt⟩ : Fin r).castSucc := Fin.ext rfl
      rw [hi]
      exact hinit ⟨i.1, hlt⟩
    · have hi : i = Fin.last r := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [hi]
      exact hlast_zero

/-! ## List-based Vandermonde theorems (T08 / T09 interface) -/

private theorem nodup_getElem_ne {α : Type} {l : List α} (hnd : l.Nodup)
    {i k : Nat} (hi : i < l.length) (hk : k < l.length) (hne : i ≠ k) :
    l[i] ≠ l[k] := by
  induction l generalizing i k with
  | nil => simp at hi
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hnotmem, hnd_tl⟩
    cases i with
    | zero =>
      cases k with
      | zero => exact absurd rfl hne
      | succ k' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        intro heq
        apply hnotmem
        rw [heq]
        exact List.getElem_mem (by simp at hk; omega)
    | succ i' =>
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        intro heq
        apply hnotmem
        rw [← heq]
        exact List.getElem_mem (by simp at hi; omega)
      | succ k' =>
        simp only [List.getElem_cons_succ]
        exact ih hnd_tl (by simp at hi; omega) (by simp at hk; omega) (by omega)

/-- **T08 (List-based Vandermonde theorem)**:
Given a list `ts : List (Nat × Rat)` of `(exponent, coefficient)` pairs with pairwise distinct
exponents, if the sparse univariate polynomial evaluates to `0` at `2^0, 2^1, ..., 2^(r-1)`
where `r = ts.length`, then every coefficient in `ts` is `0`. -/
theorem vandermonde_list_eq_zero
    (ts : List (Nat × Rat))
    (hnd : (ts.map Prod.fst).Nodup)
    (hsys : ∀ j : Nat, j < ts.length →
      (ts.map (fun (e, c) => c * ((2 : Rat) ^ j) ^ e)).foldl (· + ·) 0 = 0) :
    ∀ p ∈ ts, p.2 = 0 := by
  let z : Fin ts.length → Rat := fun i => (2 : Rat) ^ (ts[i.1]).1
  let c : Fin ts.length → Rat := fun i => (ts[i.1]).2
  have hdist : ∀ i k : Fin ts.length, i ≠ k → z i ≠ z k := by
    intro i k hik hz
    have hexp : (ts[i.1]).1 = (ts[k.1]).1 := two_pow_injective hz
    have hne_val : i.1 ≠ k.1 := fun h => hik (Fin.ext h)
    have hmap_ne := nodup_getElem_ne hnd
      (by simp) (by simp) hne_val
    simp only [List.getElem_map] at hmap_ne
    exact hmap_ne hexp
  have hsys' : ∀ j : Fin ts.length, finSum (fun i => c i * (z i) ^ j.1) = 0 := by
    intro j
    have hj := hsys j.1 j.2
    rw [foldl_add_eq_finSum] at hj
    have hlen : (ts.map (fun (e, c) => c * ((2 : Rat) ^ j.1) ^ e)).length = ts.length :=
      List.length_map _
    have hconv :
        finSum (fun i : Fin ts.length => c i * (z i) ^ j.1) =
        finSum (fun i : Fin (ts.map (fun (e, c) => c * ((2 : Rat) ^ j.1) ^ e)).length =>
          (ts.map (fun (e, c) => c * ((2 : Rat) ^ j.1) ^ e))[i.1]) := by
      have hcast : ∀ {n m : Nat} (h : n = m) (f : Fin n → Rat) (g : Fin m → Rat),
          (∀ (k : Nat) (hk : k < n), f ⟨k, hk⟩ = g ⟨k, h ▸ hk⟩) →
          finSum f = finSum g := by
        intro n m h
        subst h
        intro f g hfg
        exact finSum_congr (fun i => hfg i.1 i.2)
      apply hcast hlen.symm
      intro k hk
      simp only [List.getElem_map, c, z]
      rw [rat_pow_pow_comm]
    rw [hconv]
    exact hj
  have hc_zero := vandermonde_eq_zero_of_distinct z c hdist hsys'
  intro p hp
  rcases List.mem_iff_getElem.mp hp with ⟨idx, hidx, rfl⟩
  exact hc_zero ⟨idx, hidx⟩

/-- **T08/T09 (Extended-size list-based Vandermonde theorem)**:
If `ts.length ≤ m` and the polynomial vanishes at `2^0, ..., 2^(m-1)`, then every
coefficient in `ts` is `0`. -/
theorem vandermonde_list_eq_zero_of_le
    (ts : List (Nat × Rat)) (m : Nat)
    (hle : ts.length ≤ m)
    (hnd : (ts.map Prod.fst).Nodup)
    (hsys : ∀ j : Nat, j < m →
      (ts.map (fun (e, c) => c * ((2 : Rat) ^ j) ^ e)).foldl (· + ·) 0 = 0) :
    ∀ p ∈ ts, p.2 = 0 :=
  vandermonde_list_eq_zero ts hnd (fun j hj => hsys j (Nat.lt_of_lt_of_le hj hle))

/-! ## Explicit Vandermonde determinant product -/

/-- Explicit Vandermonde determinant product `∏_{0 ≤ i < k < r} (z_k - z_i)`. -/
def vandermondeProd : {r : Nat} → (Fin r → Rat) → Rat
  | 0, _ => 1
  | r + 1, z =>
    vandermondeProd (fun i : Fin r => z i.castSucc) *
      finProd (fun i : Fin r => z (Fin.last r) - z i.castSucc)

/-- The Vandermonde determinant product is nonzero whenever `z₀, ..., z_{r-1}` are
pairwise distinct (T08). -/
theorem vandermondeProd_ne_zero
    {r : Nat} (z : Fin r → Rat)
    (hdist : ∀ i k : Fin r, i ≠ k → z i ≠ z k) :
    vandermondeProd z ≠ 0 := by
  induction r with
  | zero =>
    simp only [vandermondeProd]
    decide
  | succ r ih =>
    simp only [vandermondeProd]
    intro hmul
    rcases Rat.mul_eq_zero.mp hmul with h1 | h2
    · apply ih (fun i => z i.castSucc) _ h1
      intro i k hik
      apply hdist i.castSucc k.castSucc
      intro heq
      exact hik (Fin.ext (by simpa using congrArg Fin.val heq))
    · apply finProd_ne_zero (f := fun i : Fin r => z (Fin.last r) - z i.castSucc) _ h2
      intro i hsub
      have hne : z (Fin.last r) ≠ z i.castSucc := by
        apply hdist (Fin.last r) i.castSucc
        intro heq
        have hval := congrArg Fin.val heq
        simp at hval
        omega
      exact hne (by grind)

/-- Vandermonde determinant product at dyadic points `z_i = 2^{e_i}` is nonzero for
pairwise distinct exponents `e_i`. -/
theorem vandermondeProd_two_pow_ne_zero
    {r : Nat} (e : Fin r → Nat)
    (hdist : ∀ i k : Fin r, i ≠ k → e i ≠ e k) :
    vandermondeProd (fun i => (2 : Rat) ^ (e i)) ≠ 0 :=
  vandermondeProd_ne_zero (fun i => (2 : Rat) ^ (e i))
    (fun i k hik hpow => hdist i k hik (two_pow_injective hpow))

end VerifiedDifferentialTesting.Algebra
