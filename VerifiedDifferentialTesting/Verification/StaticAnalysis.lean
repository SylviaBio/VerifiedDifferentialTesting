import VerifiedDifferentialTesting.Algebra.PolyCore
import VerifiedDifferentialTesting.Algebra.Sparsity
import VerifiedDifferentialTesting.Semantics.Syntax
import VerifiedDifferentialTesting.Semantics.PolynomialSemantics

/-!
# Sound Static Degree and Sparsity Analysis (Roadmap Task T13)

Implements compositional static analysis for both arithmetic expression trees (`Program n`)
and straight-line programs / DAGs (`SLP n k`, `RootedSLP n`), computing sound upper bounds
`(d, s)` on individual-variable degree `d` and monomial sparsity `s`:

- `inferBounds : Program n → Nat × Nat` (AST analysis, P4.1 table):
  - `const _` ↦ `(0, 1)`
  - `var _`   ↦ `(1, 1)`
  - `add a b` ↦ `(max d₁ d₂, s₁ + s₂)`
  - `sub a b` ↦ `(max d₁ d₂, s₁ + s₂)`
  - `mul a b` ↦ `(d₁ + d₂, s₁ * s₂)`
- `inferBoundsSLP : SLP n k → (Fin k → Nat × Nat)` and
  `inferBoundsRootedSLP : RootedSLP n → Nat × Nat`:
  DAG/SLP static analysis running in `O(k)` steps via an array of register bounds without
  unfolding shared subexpressions.
- `combinedBounds : Program n → Program n → Nat × Nat`:
  joint degree and sparsity upper bounds valid for both programs simultaneously.

Main theorems proved (Task T13):
1. `inferBounds_sparsity_pos`: `1 ≤ (inferBounds P).2`
2. `inferBounds_sound`: `Algebra.IsBoundedSparse P (inferBounds P).1 (inferBounds P).2`
3. `inferBoundsSLP_sound`:
   `(Semantics.toMvPolySLP S i).IsBoundedSparse (inferBoundsSLP S i).1 (inferBoundsSLP S i).2`
4. `inferBoundsRootedSLP_sound`:
   `Algebra.IsBoundedSparseSLP S (inferBoundsRootedSLP S).1 (inferBoundsRootedSLP S).2`
5. `combinedBounds_sound_left`, `combinedBounds_sound_right`, `combinedBounds_sound`,
   and `combinedBounds_sparsity_pos`.

Zero external dependencies: pure Lean 4.36.0 (`Init` and `Std`).
-/

namespace VerifiedDifferentialTesting.Verification

open VerifiedDifferentialTesting.Semantics
open VerifiedDifferentialTesting.Algebra

/-! ## AST Static Analysis (`Program n`) -/

/-- **T13 (AST Static Degree & Sparsity Analysis)**:
Compositional abstract interpretation computing `(degree_bound, sparsity_bound)` for an
arithmetic expression tree `P : Program n` following the exact P4.1 inference table. -/
def inferBounds {n : Nat} : Semantics.Program n → Nat × Nat
  | .const _ => (0, 1)
  | .var _   => (1, 1)
  | .add a b =>
    let (d₁, s₁) := inferBounds a
    let (d₂, s₂) := inferBounds b
    (max d₁ d₂, s₁ + s₂)
  | .sub a b =>
    let (d₁, s₁) := inferBounds a
    let (d₂, s₂) := inferBounds b
    (max d₁ d₂, s₁ + s₂)
  | .mul a b =>
    let (d₁, s₁) := inferBounds a
    let (d₂, s₂) := inferBounds b
    (d₁ + d₂, s₁ * s₂)

@[simp]
theorem inferBounds_const {n : Nat} (c : Rat) :
    inferBounds (n := n) (.const c) = (0, 1) := rfl

@[simp]
theorem inferBounds_var {n : Nat} (i : Fin n) :
    inferBounds (.var i) = (1, 1) := rfl

@[simp]
theorem inferBounds_add {n : Nat} (a b : Semantics.Program n) :
    inferBounds (.add a b) =
      (max (inferBounds a).1 (inferBounds b).1, (inferBounds a).2 + (inferBounds b).2) := rfl

@[simp]
theorem inferBounds_sub {n : Nat} (a b : Semantics.Program n) :
    inferBounds (.sub a b) =
      (max (inferBounds a).1 (inferBounds b).1, (inferBounds a).2 + (inferBounds b).2) := rfl

@[simp]
theorem inferBounds_mul {n : Nat} (a b : Semantics.Program n) :
    inferBounds (.mul a b) =
      ((inferBounds a).1 + (inferBounds b).1, (inferBounds a).2 * (inferBounds b).2) := rfl

/-- **T13 (Positive Sparsity Bound)**: The inferred sparsity bound of any `Program n` is
always at least `1`. -/
theorem inferBounds_sparsity_pos {n : Nat} (P : Semantics.Program n) :
    1 ≤ (inferBounds P).2 := by
  induction P with
  | const _ => exact Nat.le_refl 1
  | var _ => exact Nat.le_refl 1
  | add a b iha ihb =>
    simp only [inferBounds_add]
    omega
  | sub a b iha ihb =>
    simp only [inferBounds_sub]
    omega
  | mul a b iha ihb =>
    simp only [inferBounds_mul]
    exact Nat.mul_pos iha ihb

/-- **T13 (AST Static Analysis Soundness)**: For every arithmetic program `P : Program n`,
its compiled polynomial `toMvPoly P` is bounded in individual-variable degree by
`(inferBounds P).1` and in sparsity by `(inferBounds P).2`. -/
theorem inferBounds_sound {n : Nat} (P : Semantics.Program n) :
    Algebra.IsBoundedSparse P (inferBounds P).1 (inferBounds P).2 := by
  induction P with
  | const c =>
    exact ⟨MvPoly.degBounded_const c 0, MvPoly.sparsity_const_le c⟩
  | var i =>
    refine ⟨MvPoly.degBounded_var i (Nat.le_refl 1), ?_⟩
    rw [Semantics.toMvPoly_var, MvPoly.sparsity_var]
    exact Nat.le_refl 1
  | add a b iha ihb =>
    simp only [inferBounds_add, Algebra.IsBoundedSparse, Semantics.toMvPoly_add]
    refine ⟨?_, ?_⟩
    · exact MvPoly.degBounded_add
        (MvPoly.degBounded_mono iha.1 (Nat.le_max_left _ _))
        (MvPoly.degBounded_mono ihb.1 (Nat.le_max_right _ _))
    · exact Nat.le_trans (MvPoly.sparsity_add_le _ _) (Nat.add_le_add iha.2 ihb.2)
  | sub a b iha ihb =>
    simp only [inferBounds_sub, Algebra.IsBoundedSparse, Semantics.toMvPoly_sub]
    refine ⟨?_, ?_⟩
    · exact MvPoly.degBounded_sub
        (MvPoly.degBounded_mono iha.1 (Nat.le_max_left _ _))
        (MvPoly.degBounded_mono ihb.1 (Nat.le_max_right _ _))
    · exact Nat.le_trans (MvPoly.sparsity_sub_le _ _) (Nat.add_le_add iha.2 ihb.2)
  | mul a b iha ihb =>
    simp only [inferBounds_mul, Algebra.IsBoundedSparse, Semantics.toMvPoly_mul]
    refine ⟨?_, ?_⟩
    · exact MvPoly.degBounded_mul iha.1 ihb.1
    · exact Nat.le_trans (MvPoly.sparsity_mul_le _ _) (Nat.mul_le_mul iha.2 ihb.2)

/-! ## DAG / Straight-Line Program Static Analysis (`SLP n k`, `RootedSLP n`) -/

/-- Infer `(degree, sparsity)` bounds for a single `SLPInstr` given prior register bounds. -/
def inferBoundsSLPInstr {n k : Nat} (regs : Fin k → Nat × Nat) :
    Semantics.SLPInstr n k → Nat × Nat
  | .const _ => (0, 1)
  | .var _   => (1, 1)
  | .add a b =>
    let (d₁, s₁) := regs a
    let (d₂, s₂) := regs b
    (max d₁ d₂, s₁ + s₂)
  | .sub a b =>
    let (d₁, s₁) := regs a
    let (d₂, s₂) := regs b
    (max d₁ d₂, s₁ + s₂)
  | .mul a b =>
    let (d₁, s₁) := regs a
    let (d₂, s₂) := regs b
    (d₁ + d₂, s₁ * s₂)

/-- Compute the array of `(degree, sparsity)` bounds for all `k` registers of an `SLP n k`
in a single `O(k)` bottom-up pass without unfolding shared subexpressions. -/
def inferBoundsSLPArray {n : Nat} :
    {k : Nat} → Semantics.SLP n k → { arr : Array (Nat × Nat) // arr.size = k }
  | 0, .nil => ⟨#[], rfl⟩
  | k + 1, .snoc prev instr =>
    let ⟨arr, hlen⟩ := inferBoundsSLPArray prev
    let regs : Fin k → Nat × Nat := fun i => arr[i.val]'(by omega)
    let out := inferBoundsSLPInstr regs instr
    ⟨arr.push out, by simp [hlen]⟩

/-- **T13 (DAG/SLP Static Degree & Sparsity Analysis)**:
Analyzes a straight-line program `S : SLP n k` in `O(k)` steps without unfolding the DAG,
returning the `(degree_bound, sparsity_bound)` pair for each register `i : Fin k`. -/
def inferBoundsSLP {n k : Nat} (S : Semantics.SLP n k) : Fin k → Nat × Nat :=
  let ⟨arr, hlen⟩ := inferBoundsSLPArray S
  fun i => arr[i.val]'(by omega)

/-- **T13 (Rooted SLP Static Degree & Sparsity Analysis)**:
Computes `(degree_bound, sparsity_bound)` for the output register of a rooted SLP `S`
in `O(S.len)` steps. -/
def inferBoundsRootedSLP {n : Nat} (S : Semantics.RootedSLP n) : Nat × Nat :=
  inferBoundsSLP S.body S.output

private theorem inferBoundsSLP_snoc_lt {n k : Nat} (prev : Semantics.SLP n k)
    (instr : Semantics.SLPInstr n k) (i : Fin (k + 1)) (h : i.val < k) :
    inferBoundsSLP (Semantics.SLP.snoc prev instr) i = inferBoundsSLP prev ⟨i.val, h⟩ := by
  simp only [inferBoundsSLP, inferBoundsSLPArray]
  rw [Array.getElem_push_lt (by rw [(inferBoundsSLPArray prev).property]; exact h)]

private theorem inferBoundsSLP_snoc_ge {n k : Nat} (prev : Semantics.SLP n k)
    (instr : Semantics.SLPInstr n k) (i : Fin (k + 1)) (h : ¬ i.val < k) :
    inferBoundsSLP (Semantics.SLP.snoc prev instr) i =
      inferBoundsSLPInstr (inferBoundsSLP prev) instr := by
  simp only [inferBoundsSLP, inferBoundsSLPArray]
  have hval : i.val = (inferBoundsSLPArray prev).val.size := by
    have hsz := (inferBoundsSLPArray prev).property
    omega
  simp only [hval, Array.getElem_push_eq]

private theorem inferBoundsSLPInstr_sparsity_pos {n k : Nat} (regs : Fin k → Nat × Nat)
    (hregs : ∀ j : Fin k, 1 ≤ (regs j).2) (instr : Semantics.SLPInstr n k) :
    1 ≤ (inferBoundsSLPInstr regs instr).2 := by
  cases instr with
  | const _ => exact Nat.le_refl 1
  | var _ => exact Nat.le_refl 1
  | add a b =>
    simp only [inferBoundsSLPInstr]
    have ha := hregs a
    have hb := hregs b
    omega
  | sub a b =>
    simp only [inferBoundsSLPInstr]
    have ha := hregs a
    have hb := hregs b
    omega
  | mul a b =>
    simp only [inferBoundsSLPInstr]
    exact Nat.mul_pos (hregs a) (hregs b)

/-- Every register of an SLP has inferred sparsity bound at least `1`. -/
theorem inferBoundsSLP_sparsity_pos {n k : Nat} (S : Semantics.SLP n k) (i : Fin k) :
    1 ≤ (inferBoundsSLP S i).2 := by
  induction S with
  | nil => exact nomatch i
  | @snoc k' prev instr ih =>
    by_cases h : i.val < k'
    · rw [inferBoundsSLP_snoc_lt prev instr i h]
      exact ih ⟨i.val, h⟩
    · rw [inferBoundsSLP_snoc_ge prev instr i h]
      exact inferBoundsSLPInstr_sparsity_pos (inferBoundsSLP prev) ih instr

/-- The inferred sparsity bound of any rooted SLP is at least `1`. -/
theorem inferBoundsRootedSLP_sparsity_pos {n : Nat} (S : Semantics.RootedSLP n) :
    1 ≤ (inferBoundsRootedSLP S).2 :=
  inferBoundsSLP_sparsity_pos S.body S.output

private theorem inferBoundsSLPInstr_sound {n k : Nat}
    (polys : Fin k → MvPoly n) (bounds : Fin k → Nat × Nat)
    (hregs : ∀ j : Fin k, (polys j).IsBoundedSparse (bounds j).1 (bounds j).2)
    (instr : Semantics.SLPInstr n k) :
    (Semantics.toMvPolySLPInstr polys instr).IsBoundedSparse
      (inferBoundsSLPInstr bounds instr).1 (inferBoundsSLPInstr bounds instr).2 := by
  cases instr with
  | const c =>
    exact ⟨MvPoly.degBounded_const c 0, MvPoly.sparsity_const_le c⟩
  | var i =>
    refine ⟨MvPoly.degBounded_var i (Nat.le_refl 1), ?_⟩
    rw [Semantics.toMvPolySLPInstr, MvPoly.sparsity_var]
    exact Nat.le_refl 1
  | add a b =>
    have ha := hregs a
    have hb := hregs b
    simp only [Semantics.toMvPolySLPInstr, inferBoundsSLPInstr]
    refine ⟨?_, ?_⟩
    · exact MvPoly.degBounded_add
        (MvPoly.degBounded_mono ha.1 (Nat.le_max_left _ _))
        (MvPoly.degBounded_mono hb.1 (Nat.le_max_right _ _))
    · exact Nat.le_trans (MvPoly.sparsity_add_le _ _) (Nat.add_le_add ha.2 hb.2)
  | sub a b =>
    have ha := hregs a
    have hb := hregs b
    simp only [Semantics.toMvPolySLPInstr, inferBoundsSLPInstr]
    refine ⟨?_, ?_⟩
    · exact MvPoly.degBounded_sub
        (MvPoly.degBounded_mono ha.1 (Nat.le_max_left _ _))
        (MvPoly.degBounded_mono hb.1 (Nat.le_max_right _ _))
    · exact Nat.le_trans (MvPoly.sparsity_sub_le _ _) (Nat.add_le_add ha.2 hb.2)
  | mul a b =>
    have ha := hregs a
    have hb := hregs b
    simp only [Semantics.toMvPolySLPInstr, inferBoundsSLPInstr]
    refine ⟨?_, ?_⟩
    · exact MvPoly.degBounded_mul ha.1 hb.1
    · exact Nat.le_trans (MvPoly.sparsity_mul_le _ _) (Nat.mul_le_mul ha.2 hb.2)

/-- **T13 (SLP Register-Wise Static Analysis Soundness)**: For every straight-line program
`S : SLP n k` and every register `i : Fin k`, the compiled polynomial `toMvPolySLP S i` is
`(d, s)`-bounded-sparse where `(d, s) = inferBoundsSLP S i`. -/
theorem inferBoundsSLP_sound {n k : Nat} (S : Semantics.SLP n k) (i : Fin k) :
    (Semantics.toMvPolySLP S i).IsBoundedSparse
      (inferBoundsSLP S i).1 (inferBoundsSLP S i).2 := by
  induction S with
  | nil => exact nomatch i
  | @snoc k' prev instr ih =>
    by_cases h : i.val < k'
    · rw [inferBoundsSLP_snoc_lt prev instr i h]
      simp only [Semantics.toMvPolySLP, h, ↓reduceDIte]
      exact ih ⟨i.val, h⟩
    · rw [inferBoundsSLP_snoc_ge prev instr i h]
      simp only [Semantics.toMvPolySLP, h, ↓reduceDIte]
      exact inferBoundsSLPInstr_sound (Semantics.toMvPolySLP prev) (inferBoundsSLP prev) ih instr

/-- **T13 (Rooted SLP Static Analysis Soundness)**: For every rooted straight-line program
`S : RootedSLP n`, `S` is `(d, s)`-bounded-sparse where `(d, s) = inferBoundsRootedSLP S`. -/
theorem inferBoundsRootedSLP_sound {n : Nat} (S : Semantics.RootedSLP n) :
    Algebra.IsBoundedSparseSLP S (inferBoundsRootedSLP S).1 (inferBoundsRootedSLP S).2 :=
  inferBoundsSLP_sound S.body S.output

/-! ## Combined Bounds for Program Pairs -/

/-- **T13 (Combined Bounds for Two AST Programs)**: Computes joint degree and sparsity upper
bounds `(max d₁ d₂, max s₁ s₂)` valid simultaneously for both `P` and `Q`. -/
def combinedBounds {n : Nat} (P Q : Semantics.Program n) : Nat × Nat :=
  (max (inferBounds P).1 (inferBounds Q).1, max (inferBounds P).2 (inferBounds Q).2)

/-- Soundness of `combinedBounds P Q` for the left program `P`. -/
theorem combinedBounds_sound_left {n : Nat} (P Q : Semantics.Program n) :
    Algebra.IsBoundedSparse P (combinedBounds P Q).1 (combinedBounds P Q).2 :=
  Algebra.IsBoundedSparse.mono (inferBounds_sound P)
    (Nat.le_max_left _ _) (Nat.le_max_left _ _)

/-- Soundness of `combinedBounds P Q` for the right program `Q`. -/
theorem combinedBounds_sound_right {n : Nat} (P Q : Semantics.Program n) :
    Algebra.IsBoundedSparse Q (combinedBounds P Q).1 (combinedBounds P Q).2 :=
  Algebra.IsBoundedSparse.mono (inferBounds_sound Q)
    (Nat.le_max_right _ _) (Nat.le_max_right _ _)

/-- **T13 (Combined Bounds Soundness)**: Both `P` and `Q` are bounded-sparse with respect to
`combinedBounds P Q`. -/
theorem combinedBounds_sound {n : Nat} (P Q : Semantics.Program n) :
    Algebra.IsBoundedSparse P (combinedBounds P Q).1 (combinedBounds P Q).2 ∧
      Algebra.IsBoundedSparse Q (combinedBounds P Q).1 (combinedBounds P Q).2 :=
  ⟨combinedBounds_sound_left P Q, combinedBounds_sound_right P Q⟩

/-- **T13 (Combined Bounds Positivity)**: The combined sparsity bound is always at least `1`. -/
theorem combinedBounds_sparsity_pos {n : Nat} (P Q : Semantics.Program n) :
    1 ≤ (combinedBounds P Q).2 :=
  Nat.le_trans (inferBounds_sparsity_pos P) (Nat.le_max_left _ _)

/-- Combined degree and sparsity bounds for a pair of rooted straight-line programs. -/
def combinedBoundsSLP {n : Nat} (S₁ S₂ : Semantics.RootedSLP n) : Nat × Nat :=
  (max (inferBoundsRootedSLP S₁).1 (inferBoundsRootedSLP S₂).1,
   max (inferBoundsRootedSLP S₁).2 (inferBoundsRootedSLP S₂).2)

/-- Soundness of `combinedBoundsSLP` for both rooted SLPs. -/
theorem combinedBoundsSLP_sound {n : Nat} (S₁ S₂ : Semantics.RootedSLP n) :
    Algebra.IsBoundedSparseSLP S₁ (combinedBoundsSLP S₁ S₂).1 (combinedBoundsSLP S₁ S₂).2 ∧
      Algebra.IsBoundedSparseSLP S₂ (combinedBoundsSLP S₁ S₂).1 (combinedBoundsSLP S₁ S₂).2 :=
  ⟨MvPoly.IsBoundedSparse.mono (inferBoundsRootedSLP_sound S₁)
      (Nat.le_max_left _ _) (Nat.le_max_left _ _),
   MvPoly.IsBoundedSparse.mono (inferBoundsRootedSLP_sound S₂)
      (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩

/-- Positivity of the combined sparsity bound for two rooted SLPs. -/
theorem combinedBoundsSLP_sparsity_pos {n : Nat} (S₁ S₂ : Semantics.RootedSLP n) :
    1 ≤ (combinedBoundsSLP S₁ S₂).2 :=
  Nat.le_trans (inferBoundsRootedSLP_sparsity_pos S₁) (Nat.le_max_left _ _)

end VerifiedDifferentialTesting.Verification
