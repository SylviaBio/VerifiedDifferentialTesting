import VerifiedDifferentialTesting.HittingSet.Multivariate
import VerifiedDifferentialTesting.HittingSet.Univariate
import VerifiedDifferentialTesting.Algebra.Sparsity
import VerifiedDifferentialTesting.Semantics.Equivalence

/-!
# Multivariate Sparse Hitting Set Completeness & Root Theorem P0 (Roadmap Task T10 & P0)

Combines the modular Kronecker prime-separation substitution (`T06 + T07`) with the
Vandermonde univariate sparse PIT engine (`T09`) and the semantic reduction (`T01–T03`)
to prove:

1. **T10 (`exists_hittingSet_witness`, `hittingSet_complete`)**:
   Every `(d, 2 * s)`-bounded-sparse multivariate polynomial `D : MvPoly n` is identically
   zero iff it vanishes on the universal deterministic hitting set `hittingSet n d s`.
2. **Root Theorem P0 (`differential_testing_complete`)**:
   Two `(d, s)`-bounded-sparse arithmetic programs `P Q : Semantics.Program n` are
   semantically equivalent on all of `Rat^n` iff they agree on the finite universal
   deterministic hitting set `hittingSet n d s`.
3. **SLP / DAG Root Theorem (`slp_differential_testing_complete`)**:
   The same completeness theorem for rooted straight-line programs `S₁ S₂ : Semantics.RootedSLP n`.
4. **Counterexample Witness Corollaries**:
   `exists_differential_testing_counterexample` and `exists_slp_differential_testing_counterexample`.

Zero external dependencies: pure Lean 4.36.0.
-/

namespace VerifiedDifferentialTesting.HittingSet

/-- **T10 (Multivariate Sparse Hitting Set Witness)**:
    Every nonzero `(d, 2 * s)`-bounded-sparse multivariate polynomial `D : MvPoly n`
    evaluates to a nonzero rational at some point `x ∈ hittingSet n d s`. -/
theorem exists_hittingSet_witness {n d s : Nat} (D : MvPoly n)
    (hD : D.IsBoundedSparse d (2 * s)) (hne : D ≠ 0) :
    ∃ x ∈ hittingSet n d s, D.eval x ≠ 0 := by
  rcases Algebra.exists_prime_substPoly_ne_zero D hne hD.1 hD.2 with ⟨p, hp_mem, hsub_ne⟩
  have hsub_sp : (Algebra.substPoly d p D).sparsity ≤ 2 * s :=
    Nat.le_trans (Algebra.substPoly_sparsity_le d p D) hD.2
  rcases exists_uni_witness (Algebra.substPoly d p D) (2 * s) hsub_sp hsub_ne with
    ⟨j, hj_lt, heval_ne⟩
  refine ⟨testPoint n d p j, testPoint_mem_hittingSet hp_mem hj_lt, ?_⟩
  rw [testPoint_eq_substPoint, ← Algebra.eval_substPoly d p D ((2 : Rat) ^ j)]
  exact heval_ne

/-- **T10 (Multivariate Sparse Hitting Set Completeness)**:
    A `(d, 2 * s)`-bounded-sparse multivariate polynomial `D : MvPoly n` is identically zero
    iff it vanishes at every point of the universal hitting set `hittingSet n d s`. -/
theorem hittingSet_complete {n d s : Nat} (D : MvPoly n)
    (hD : D.IsBoundedSparse d (2 * s)) :
    D = 0 ↔ ∀ x ∈ hittingSet n d s, D.eval x = 0 := by
  constructor
  · intro hzero x _
    rw [hzero, MvPoly.eval_zero]
  · intro hall
    cases hterms : D.terms with
    | nil =>
      exact (MvPoly.sparsity_eq_zero_iff D).mp (by simp [MvPoly.sparsity, hterms])
    | cons hd tl =>
      exfalso
      have hne : D ≠ 0 := by
        intro hzero
        have hsp : D.sparsity = 0 := (MvPoly.sparsity_eq_zero_iff D).mpr hzero
        simp [MvPoly.sparsity, hterms] at hsp
      rcases exists_hittingSet_witness D hD hne with ⟨x, hx_mem, hx_ne⟩
      exact hx_ne (hall x hx_mem)

private theorem rat_sub_eq_zero_iff (a b : Rat) : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    grind
  · rintro rfl
    grind

/-- **Root Theorem P0 (`differential_testing_complete`, Roadmap Section 10.1)**:
    Two `(d, s)`-bounded-sparse arithmetic programs `P Q : Semantics.Program n` are
    semantically equivalent on all of `Rat^n` iff they agree on the finite universal
    deterministic hitting set `hittingSet n d s`. -/
theorem differential_testing_complete {n d s : Nat}
    (P Q : Semantics.Program n)
    (hP : Algebra.IsBoundedSparse P d s)
    (hQ : Algebra.IsBoundedSparse Q d s) :
    Semantics.ProgramEquivalent P Q ↔
      ∀ x ∈ hittingSet n d s, Semantics.eval P x = Semantics.eval Q x := by
  have hD : (Semantics.toMvPoly P - Semantics.toMvPoly Q).IsBoundedSparse d (2 * s) :=
    Algebra.program_diff_isBoundedSparse P Q hP hQ
  rw [Semantics.equiv_iff_polynomial_sub_eq_zero P Q, hittingSet_complete _ hD]
  constructor
  · intro h x hx
    have hsub := h x hx
    rw [MvPoly.eval_sub, ← Semantics.eval_eq_polynomial_eval P x,
      ← Semantics.eval_eq_polynomial_eval Q x] at hsub
    exact (rat_sub_eq_zero_iff _ _).mp hsub
  · intro h x hx
    rw [MvPoly.eval_sub, ← Semantics.eval_eq_polynomial_eval P x,
      ← Semantics.eval_eq_polynomial_eval Q x]
    exact (rat_sub_eq_zero_iff _ _).mpr (h x hx)

/-- **Counterexample Corollary for Arithmetic Programs (P0)**:
    If two `(d, s)`-bounded-sparse arithmetic programs are not semantically equivalent,
    there exists a distinguishing input `x ∈ hittingSet n d s`. -/
theorem exists_differential_testing_counterexample {n d s : Nat}
    (P Q : Semantics.Program n)
    (hP : Algebra.IsBoundedSparse P d s)
    (hQ : Algebra.IsBoundedSparse Q d s)
    (hne : ¬ Semantics.ProgramEquivalent P Q) :
    ∃ x ∈ hittingSet n d s, Semantics.eval P x ≠ Semantics.eval Q x := by
  have hD : (Semantics.toMvPoly P - Semantics.toMvPoly Q).IsBoundedSparse d (2 * s) :=
    Algebra.program_diff_isBoundedSparse P Q hP hQ
  have hDne : Semantics.toMvPoly P - Semantics.toMvPoly Q ≠ 0 :=
    fun hzero => hne ((Semantics.equiv_iff_polynomial_sub_eq_zero P Q).mpr hzero)
  rcases exists_hittingSet_witness _ hD hDne with ⟨x, hx_mem, hx_ne⟩
  refine ⟨x, hx_mem, fun heq => hx_ne ?_⟩
  rw [MvPoly.eval_sub, ← Semantics.eval_eq_polynomial_eval P x,
    ← Semantics.eval_eq_polynomial_eval Q x]
  exact (rat_sub_eq_zero_iff _ _).mpr heq

/-- **SLP / DAG Root Theorem (`slp_differential_testing_complete`, Roadmap P0)**:
    Two `(d, s)`-bounded-sparse rooted straight-line programs `S₁ S₂ : Semantics.RootedSLP n`
    are semantically equivalent on all of `Rat^n` iff they agree on `hittingSet n d s`. -/
theorem slp_differential_testing_complete {n d s : Nat}
    (S₁ S₂ : Semantics.RootedSLP n)
    (hS₁ : Algebra.IsBoundedSparseSLP S₁ d s)
    (hS₂ : Algebra.IsBoundedSparseSLP S₂ d s) :
    Semantics.SLPEquivalent S₁ S₂ ↔
      ∀ x ∈ hittingSet n d s, Semantics.evalRootedSLP S₁ x = Semantics.evalRootedSLP S₂ x := by
  have hD : (Semantics.toMvPolyRootedSLP S₁ - Semantics.toMvPolyRootedSLP S₂).IsBoundedSparse d (2 * s) :=
    Algebra.slp_diff_isBoundedSparse S₁ S₂ hS₁ hS₂
  rw [Semantics.slp_equiv_iff_polynomial_sub_eq_zero S₁ S₂, hittingSet_complete _ hD]
  constructor
  · intro h x hx
    have hsub := h x hx
    rw [MvPoly.eval_sub, ← Semantics.evalRootedSLP_eq_polynomial_eval S₁ x,
      ← Semantics.evalRootedSLP_eq_polynomial_eval S₂ x] at hsub
    exact (rat_sub_eq_zero_iff _ _).mp hsub
  · intro h x hx
    rw [MvPoly.eval_sub, ← Semantics.evalRootedSLP_eq_polynomial_eval S₁ x,
      ← Semantics.evalRootedSLP_eq_polynomial_eval S₂ x]
    exact (rat_sub_eq_zero_iff _ _).mpr (h x hx)

/-- **Counterexample Corollary for Rooted SLPs (P0)**:
    If two `(d, s)`-bounded-sparse rooted SLPs are not semantically equivalent,
    there exists a distinguishing input `x ∈ hittingSet n d s`. -/
theorem exists_slp_differential_testing_counterexample {n d s : Nat}
    (S₁ S₂ : Semantics.RootedSLP n)
    (hS₁ : Algebra.IsBoundedSparseSLP S₁ d s)
    (hS₂ : Algebra.IsBoundedSparseSLP S₂ d s)
    (hne : ¬ Semantics.SLPEquivalent S₁ S₂) :
    ∃ x ∈ hittingSet n d s, Semantics.evalRootedSLP S₁ x ≠ Semantics.evalRootedSLP S₂ x := by
  have hD : (Semantics.toMvPolyRootedSLP S₁ - Semantics.toMvPolyRootedSLP S₂).IsBoundedSparse d (2 * s) :=
    Algebra.slp_diff_isBoundedSparse S₁ S₂ hS₁ hS₂
  have hDne : Semantics.toMvPolyRootedSLP S₁ - Semantics.toMvPolyRootedSLP S₂ ≠ 0 :=
    fun hzero => hne ((Semantics.slp_equiv_iff_polynomial_sub_eq_zero S₁ S₂).mpr hzero)
  rcases exists_hittingSet_witness _ hD hDne with ⟨x, hx_mem, hx_ne⟩
  refine ⟨x, hx_mem, fun heq => hx_ne ?_⟩
  rw [MvPoly.eval_sub, ← Semantics.evalRootedSLP_eq_polynomial_eval S₁ x,
    ← Semantics.evalRootedSLP_eq_polynomial_eval S₂ x]
  exact (rat_sub_eq_zero_iff _ _).mpr heq

end VerifiedDifferentialTesting.HittingSet
