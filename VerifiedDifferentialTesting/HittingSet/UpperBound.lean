import VerifiedDifferentialTesting.HittingSet.Multivariate

/-!
# Cardinality Formula and Polynomial Upper Bound for `hittingSet n d s` (Roadmap Task T11)

Establishes exact and closed-form polynomial cardinality bounds for the universal hitting set
`hittingSet n d s`:
- `hittingSetForPrime_length`: `(hittingSetForPrime n d s p).length = 2 * s`
- `hittingSet_length`: `(hittingSet n d s).length = 2 * s * Algebra.primeCount n d (2 * s)`
- `hittingSet_length_eq`:
  `(hittingSet n d s).length = 2 * s * (((2 * s) * (2 * s - 1) / 2) * (n * Algebra.bitWidth d) + 1)`
- `hittingSet_length_le_poly`:
  `(hittingSet n d s).length ≤ 4 * s ^ 3 * n * Algebra.bitWidth d + 2 * s`
- `hittingSet_length_deg_zero`: `(hittingSet n 0 s).length = 2 * s`
- Deduplication bounds: `hittingSet_dedup_length_le` (for any duplicate-free subset list)
  and computable deduplication `hittingSetDedup` with `hittingSetDedup_length_le`.

Zero external dependencies: pure Lean 4.36.0.
-/

namespace VerifiedDifferentialTesting.HittingSet

private theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (c : Nat)
    (h : ∀ a ∈ l, (f a).length = c) :
    (l.flatMap f).length = c * l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have ha : (f a).length = c := h a (List.mem_cons_self ..)
    have hrest : (rest.flatMap f).length = c * rest.length :=
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    rw [ha, hrest, Nat.mul_succ, Nat.add_comm]

/-- Each per-prime block `hittingSetForPrime n d s p` contains exactly `2 * s` points. -/
theorem hittingSetForPrime_length (n d s p : Nat) :
    (hittingSetForPrime n d s p).length = 2 * s := by
  simp [hittingSetForPrime]

/-- **T11 (Exact Cardinality in Terms of `primeCount`)**:
    `(hittingSet n d s).length = 2 * s * Algebra.primeCount n d (2 * s)`. -/
theorem hittingSet_length (n d s : Nat) :
    (hittingSet n d s).length = 2 * s * Algebra.primeCount n d (2 * s) := by
  unfold hittingSet
  rw [length_flatMap_const _ _ (2 * s) (fun p _ => hittingSetForPrime_length n d s p),
    Algebra.firstPrimes_length]

/-- **T11 (Exact Expanded Cardinality Formula)**:
    `(hittingSet n d s).length = 2 * s * (((2 * s) * (2 * s - 1) / 2) * (n * Algebra.bitWidth d) + 1)`. -/
theorem hittingSet_length_eq (n d s : Nat) :
    (hittingSet n d s).length =
      2 * s * (((2 * s) * (2 * s - 1) / 2) * (n * Algebra.bitWidth d) + 1) := by
  rw [hittingSet_length]
  rfl

/-- Elementary upper bound `(2 * s) * (2 * s - 1) / 2 ≤ 2 * s ^ 2`. -/
theorem two_s_choose2_le (s : Nat) :
    (2 * s) * (2 * s - 1) / 2 ≤ 2 * s ^ 2 := by
  have hmul : (2 * s) * (2 * s - 1) = 2 * (s * (2 * s - 1)) := Nat.mul_assoc 2 s (2 * s - 1)
  rw [hmul, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have hle : s * (2 * s - 1) ≤ s * (2 * s) := Nat.mul_le_mul_left s (Nat.sub_le (2 * s) 1)
  have heq : s * (2 * s) = 2 * s ^ 2 := by
    rw [Nat.pow_two, Nat.mul_left_comm]
  exact heq ▸ hle

/-- Upper bound on the universal prime count `Algebra.primeCount n d (2 * s)`. -/
theorem primeCount_two_mul_le (n d s : Nat) :
    Algebra.primeCount n d (2 * s) ≤ 2 * s ^ 2 * n * Algebra.bitWidth d + 1 := by
  unfold Algebra.primeCount Algebra.L
  have h1 : ((2 * s) * (2 * s - 1) / 2) * (n * Algebra.bitWidth d) ≤
      (2 * s ^ 2) * (n * Algebra.bitWidth d) :=
    Nat.mul_le_mul_right (n * Algebra.bitWidth d) (two_s_choose2_le s)
  have h2 : (2 * s ^ 2) * (n * Algebra.bitWidth d) = 2 * s ^ 2 * n * Algebra.bitWidth d := by
    rw [Nat.mul_assoc (2 * s ^ 2) n (Algebra.bitWidth d)]
  omega

/-- **T11 (Closed-Form Polynomial Upper Bound)**:
    `(hittingSet n d s).length ≤ 4 * s ^ 3 * n * Algebra.bitWidth d + 2 * s`. -/
theorem hittingSet_length_le_poly (n d s : Nat) :
    (hittingSet n d s).length ≤ 4 * s ^ 3 * n * Algebra.bitWidth d + 2 * s := by
  rw [hittingSet_length]
  have hK := primeCount_two_mul_le n d s
  have hmul := Nat.mul_le_mul_left (2 * s) hK
  have hrew : 2 * s * (2 * s ^ 2 * n * Algebra.bitWidth d + 1) =
      4 * s ^ 3 * n * Algebra.bitWidth d + 2 * s := by
    rw [Nat.mul_add, Nat.mul_one]
    congr 1
    have hs3 : s ^ 3 = s * s ^ 2 := by
      rw [Nat.pow_succ, Nat.mul_comm]
    calc
      2 * s * (2 * s ^ 2 * n * Algebra.bitWidth d)
          = (2 * s * (2 * s ^ 2)) * n * Algebra.bitWidth d := by
            rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      _ = (4 * (s * s ^ 2)) * n * Algebra.bitWidth d := by
            congr 2
            calc
              2 * s * (2 * s ^ 2) = 2 * (s * (2 * s ^ 2)) := Nat.mul_assoc 2 s _
              _ = 2 * (2 * (s * s ^ 2)) := by rw [Nat.mul_left_comm s 2 (s ^ 2)]
              _ = (2 * 2) * (s * s ^ 2) := (Nat.mul_assoc 2 2 _).symm
              _ = 4 * (s * s ^ 2) := rfl
      _ = 4 * s ^ 3 * n * Algebra.bitWidth d := by rw [hs3]
  omega

/-- **T11 (Constant-Degree Special Case `d = 0`)**:
    When `d = 0`, `Algebra.bitWidth 0 = 0`, so `primeCount n 0 (2 * s) = 1` and
    `(hittingSet n 0 s).length = 2 * s`. -/
theorem hittingSet_length_deg_zero (n s : Nat) :
    (hittingSet n 0 s).length = 2 * s := by
  rw [hittingSet_length_eq, Algebra.bitWidth_zero]
  simp

/-! ## Deduplication Bounds -/

private theorem mem_split_list {α : Type} {a : α} {l : List α} (h : a ∈ l) :
    ∃ u v, l = u ++ a :: v := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · exact ⟨[], xs, rfl⟩
    · rcases ih h' with ⟨u, v, rfl⟩
      exact ⟨x :: u, v, rfl⟩

private theorem nodup_length_le_of_subset {α : Type} {l₁ l₂ : List α}
    (hnodup : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) :
    l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨ha_not, hrest_nodup⟩
    have ha_mem : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    rcases mem_split_list ha_mem with ⟨u, v, rfl⟩
    have hrest_sub : ∀ x ∈ rest, x ∈ u ++ v := by
      intro x hx
      have hx_mem : x ∈ u ++ a :: v := hsub x (List.mem_cons_of_mem a hx)
      rw [List.mem_append, List.mem_cons] at hx_mem
      rw [List.mem_append]
      rcases hx_mem with hu | rfl | hv
      · exact Or.inl hu
      · exact absurd hx ha_not
      · exact Or.inr hv
    have hih := ih hrest_nodup hrest_sub
    simp only [List.length_cons, List.length_append] at hih ⊢
    omega

/-- **T11 (General Deduplication Bound)**:
    Any duplicate-free list `l` of points contained in `hittingSet n d s` has length at most
    `(hittingSet n d s).length`. -/
theorem hittingSet_dedup_length_le {n d s : Nat} (l : List (Fin n → Rat))
    (hnodup : l.Nodup) (hsub : ∀ x ∈ l, x ∈ hittingSet n d s) :
    l.length ≤ (hittingSet n d s).length :=
  nodup_length_le_of_subset hnodup hsub

/-- Computable Boolean equality test on rational vectors `Fin n → Rat`. -/
def pointEqBool {n : Nat} (x y : Fin n → Rat) : Bool :=
  (List.finRange n).all (fun i => decide (x i = y i))

theorem pointEqBool_eq_true_iff {n : Nat} (x y : Fin n → Rat) :
    pointEqBool x y = true ↔ x = y := by
  unfold pointEqBool
  rw [List.all_eq_true]
  constructor
  · intro h
    funext i
    exact of_decide_eq_true (h i (List.mem_finRange i))
  · rintro rfl i _
    exact decide_eq_true rfl

/-- Computable deduplication of a list of points in `Fin n → Rat`. -/
def dedupPoints {n : Nat} : List (Fin n → Rat) → List (Fin n → Rat)
  | [] => []
  | x :: xs =>
    let rest := dedupPoints xs
    if rest.any (pointEqBool x) then rest else x :: rest

theorem mem_dedupPoints_iff {n : Nat} (l : List (Fin n → Rat)) (y : Fin n → Rat) :
    y ∈ dedupPoints l ↔ y ∈ l := by
  induction l with
  | nil => simp [dedupPoints]
  | cons x xs ih =>
    simp only [dedupPoints]
    split
    · rename_i hany
      rw [List.any_eq_true] at hany
      rcases hany with ⟨z, hz_mem, hxz⟩
      have hxz_eq : x = z := (pointEqBool_eq_true_iff x z).mp hxz
      rw [ih, List.mem_cons]
      constructor
      · intro hy; exact Or.inr hy
      · rintro (rfl | hy)
        · exact ih.mp (hxz_eq.symm ▸ hz_mem)
        · exact hy
    · simp only [List.mem_cons, ih]

theorem dedupPoints_nodup {n : Nat} (l : List (Fin n → Rat)) :
    (dedupPoints l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [dedupPoints]
    split
    · exact ih
    · rename_i hnot
      rw [List.nodup_cons]
      refine ⟨?_, ih⟩
      intro hx
      apply hnot
      rw [List.any_eq_true]
      exact ⟨x, hx, (pointEqBool_eq_true_iff x x).mpr rfl⟩

/-- Computable deduplicated universal hitting set `H_{n,d,s}`. -/
def hittingSetDedup (n d s : Nat) : List (Fin n → Rat) :=
  dedupPoints (hittingSet n d s)

theorem mem_hittingSetDedup_iff {n d s : Nat} {x : Fin n → Rat} :
    x ∈ hittingSetDedup n d s ↔ x ∈ hittingSet n d s :=
  mem_dedupPoints_iff (hittingSet n d s) x

theorem hittingSetDedup_nodup (n d s : Nat) :
    (hittingSetDedup n d s).Nodup :=
  dedupPoints_nodup (hittingSet n d s)

/-- Deduplicating `hittingSet n d s` never increases its cardinality. -/
theorem hittingSetDedup_length_le (n d s : Nat) :
    (hittingSetDedup n d s).length ≤ (hittingSet n d s).length :=
  hittingSet_dedup_length_le (hittingSetDedup n d s) (hittingSetDedup_nodup n d s)
    (fun _ hx => mem_hittingSetDedup_iff.mp hx)

end VerifiedDifferentialTesting.HittingSet
