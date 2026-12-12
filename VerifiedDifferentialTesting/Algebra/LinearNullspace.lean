import Std
import Init.Data.Rat.Lemmas
import VerifiedDifferentialTesting.Algebra.Vandermonde

/-!
# Exact Linear Nullspace over `Rat` (Supporting Roadmap Task T12)

This module proves the fundamental finite-dimensional linear algebra lemma over `Rat`:
every homogeneous linear system `A c = 0` with `m` equations and `q` unknowns satisfying
`m < q` admits a nonzero solution `c : Fin q → Rat`.

The proof proceeds by elementary Gaussian elimination via induction on the number of rows `m`:
- Base case `m = 0`: `q ≥ 1`, pick the first standard basis vector `e₀`.
- Inductive step `m + 1 < q`:
  - If row `0` is identically zero, drop row `0` and apply the induction hypothesis.
  - Otherwise pick a pivot column `k` with `A 0 k ≠ 0`, eliminate column `k` from rows
    `1, ..., m` to obtain an `m × (q - 1)` system, invoke the induction hypothesis to get
    a nonzero kernel vector `c'`, and back-substitute
    `c k := -((A 0 k)⁻¹ * ∑_{j ≠ k} A 0 j * c' j)`.

This directly supports Task T12 (universal hitting set lower bound `|H| ≥ min(2s, (d + 1)^n)`).
Zero external dependencies: pure Lean 4.36.0 (`Init` and `Std`).
-/

namespace VerifiedDifferentialTesting.Algebra

/-- **Non-trivial kernel lemma over `Rat` (supporting T12)**:
For any `m × q` matrix `A : Fin m → Fin q → Rat` with `m < q`, there exists a nonzero vector
`c : Fin q → Rat` such that `∑_{j : Fin q} A r j * c j = 0` for every row `r : Fin m`. -/
theorem exists_nonzero_kernel_vec
    {m q : Nat} (A : Fin m → Fin q → Rat) (h : m < q) :
    ∃ c : Fin q → Rat, (∃ j : Fin q, c j ≠ 0) ∧
      ∀ r : Fin m, finSum (fun j => A r j * c j) = 0 := by
  induction m generalizing q with
  | zero =>
    let j0 : Fin q := ⟨0, h⟩
    refine ⟨fun j => if j = j0 then 1 else 0, ?_, ?_⟩
    · refine ⟨j0, ?_⟩
      simp
    · intro r
      exact r.elim0
  | succ m ih =>
    cases q with
    | zero => omega
    | succ q' =>
      let row0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
      by_cases hpivot : ∃ k : Fin (q' + 1), A row0 k ≠ 0
      · rcases hpivot with ⟨k, hk⟩
        let p : Rat := A row0 k
        have hp : p ≠ 0 := hk
        let A' : Fin m → Fin q' → Rat := fun r j =>
          A r.succ (skipIdx k j) - A r.succ k * p⁻¹ * A row0 (skipIdx k j)
        have hmq' : m < q' := by omega
        rcases ih A' hmq' with ⟨c', ⟨j0, hj0⟩, hker'⟩
        let S : Rat := finSum (fun j : Fin q' => A row0 (skipIdx k j) * c' j)
        let ck : Rat := -(p⁻¹ * S)
        let c : Fin (q' + 1) → Rat := fun i =>
          if hi : i = k then ck else c' (unskipIdx k i hi)
        have hc_k : c k = ck := by simp [c]
        have hc_skip : ∀ j : Fin q', c (skipIdx k j) = c' j := by
          intro j
          simp [c, skipIdx_ne k j, unskipIdx_skipIdx]
        refine ⟨c, ?_, ?_⟩
        · refine ⟨skipIdx k j0, ?_⟩
          rw [hc_skip j0]
          exact hj0
        · intro r
          by_cases hr0 : r.1 = 0
          · have hr : r = row0 := Fin.ext hr0
            rw [hr, finSum_split k]
            rw [hc_k]
            have hrest :
                finSum (fun j : Fin q' => A row0 (skipIdx k j) * c (skipIdx k j)) = S :=
              finSum_congr (fun j => by rw [hc_skip j])
            rw [hrest]
            change p * -(p⁻¹ * S) + S = 0
            have hpinv : p * p⁻¹ = 1 := Rat.mul_inv_cancel p hp
            have hstep : p * -(p⁻¹ * S) = -(p * p⁻¹ * S) := by grind
            rw [hstep, hpinv]
            grind
          · have hrpos : 0 < r.1 := by omega
            let r' : Fin m := ⟨r.1 - 1, by omega⟩
            have hr : r = r'.succ := Fin.ext (by simp only [Fin.val_succ, r']; omega)
            rw [hr, finSum_split k, hc_k]
            have hrest :
                finSum (fun j : Fin q' => A r'.succ (skipIdx k j) * c (skipIdx k j)) =
                finSum (fun j : Fin q' => A r'.succ (skipIdx k j) * c' j) :=
              finSum_congr (fun j => by rw [hc_skip j])
            rw [hrest]
            have hr' := hker' r'
            have hdecomp :
                finSum (fun j : Fin q' => A' r' j * c' j) =
                finSum (fun j : Fin q' => A r'.succ (skipIdx k j) * c' j) -
                  (A r'.succ k * p⁻¹) * S := by
              have hpt :
                  finSum (fun j : Fin q' => A' r' j * c' j) =
                  finSum (fun j : Fin q' =>
                    A r'.succ (skipIdx k j) * c' j -
                      (A r'.succ k * p⁻¹) * (A row0 (skipIdx k j) * c' j)) := by
                apply finSum_congr
                intro j
                change (A r'.succ (skipIdx k j) - A r'.succ k * p⁻¹ * A row0 (skipIdx k j)) * c' j = _
                grind
              rw [hpt, finSum_sub, finSum_mul_left]
            rw [hdecomp] at hr'
            change A r'.succ k * -(p⁻¹ * S) +
              finSum (fun j : Fin q' => A r'.succ (skipIdx k j) * c' j) = 0
            grind
      · have hrow0_zero : ∀ j : Fin (q' + 1), A row0 j = 0 := by
          intro j
          by_cases hzj : A row0 j = 0
          · exact hzj
          · exact absurd ⟨j, hzj⟩ hpivot
        let A' : Fin m → Fin (q' + 1) → Rat := fun r j => A r.succ j
        rcases ih A' (by omega) with ⟨c, hcnz, hker⟩
        refine ⟨c, hcnz, ?_⟩
        intro r
        by_cases hr0 : r.1 = 0
        · have hr : r = row0 := Fin.ext hr0
          rw [hr]
          apply finSum_eq_zero
          intro j
          rw [hrow0_zero j, Rat.zero_mul]
        · let r' : Fin m := ⟨r.1 - 1, by omega⟩
          have hr : r = r'.succ := Fin.ext (by simp only [Fin.val_succ, r']; omega)
          rw [hr]
          exact hker r'

/-- Symmetric form of `exists_nonzero_kernel_vec` with coefficients on the left
(`∑_j c_j * A_{r,j} = 0`), convenient for linear combinations of polynomials/monomials. -/
theorem exists_nonzero_kernel_vec_left
    {m q : Nat} (A : Fin m → Fin q → Rat) (h : m < q) :
    ∃ c : Fin q → Rat, (∃ j : Fin q, c j ≠ 0) ∧
      ∀ r : Fin m, finSum (fun j => c j * A r j) = 0 := by
  rcases exists_nonzero_kernel_vec A h with ⟨c, hcnz, hker⟩
  refine ⟨c, hcnz, fun r => ?_⟩
  rw [finSum_congr (fun j => Rat.mul_comm (c j) (A r j))]
  exact hker r

/-- List-indexed corollary for T12: given a finite test set `pts : List α` with
`pts.length < q` and `q` basis functions `eval : α → Fin q → Rat`, there exists a nonzero
coefficient vector `c : Fin q → Rat` whose linear combination vanishes on every `x ∈ pts`. -/
theorem exists_nonzero_kernel_vec_list
    {α : Type} {q : Nat} (pts : List α) (eval : α → Fin q → Rat) (h : pts.length < q) :
    ∃ c : Fin q → Rat, (∃ j : Fin q, c j ≠ 0) ∧
      ∀ x ∈ pts, finSum (fun j => c j * eval x j) = 0 := by
  let A : Fin pts.length → Fin q → Rat := fun r j => eval (pts[r.1]) j
  rcases exists_nonzero_kernel_vec_left A h with ⟨c, hcnz, hker⟩
  refine ⟨c, hcnz, fun x hx => ?_⟩
  rcases List.mem_iff_getElem.mp hx with ⟨idx, hidx, rfl⟩
  exact hker ⟨idx, hidx⟩

end VerifiedDifferentialTesting.Algebra
