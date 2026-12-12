import VerifiedDifferentialTesting.Algebra.PolyCore
import VerifiedDifferentialTesting.Algebra.Sparsity
import VerifiedDifferentialTesting.Algebra.Kronecker
import VerifiedDifferentialTesting.Algebra.PrimeSeparation
import VerifiedDifferentialTesting.Algebra.Substitution
import VerifiedDifferentialTesting.Algebra.Vandermonde
import VerifiedDifferentialTesting.Algebra.LinearNullspace
import VerifiedDifferentialTesting.Semantics.Syntax
import VerifiedDifferentialTesting.Semantics.Evaluation
import VerifiedDifferentialTesting.Semantics.PolynomialSemantics
import VerifiedDifferentialTesting.Semantics.Equivalence
import VerifiedDifferentialTesting.HittingSet.Univariate
import VerifiedDifferentialTesting.HittingSet.Multivariate
import VerifiedDifferentialTesting.HittingSet.Completeness
import VerifiedDifferentialTesting.HittingSet.UpperBound
import VerifiedDifferentialTesting.HittingSet.EncodingComplexity
import VerifiedDifferentialTesting.HittingSet.LowerBound
import VerifiedDifferentialTesting.Verification.StaticAnalysis
import VerifiedDifferentialTesting.Verification.DifferentialTesting
import VerifiedDifferentialTesting.Verification.Certificate
import VerifiedDifferentialTesting.Verification.Correctness
import VerifiedDifferentialTesting.OpenProblems.ProductStructure
import VerifiedDifferentialTesting.OpenProblems.Cancellation
import VerifiedDifferentialTesting.OpenProblems.StructuredHittingSet

/-!
# Main Theorems: Provably Complete Differential Testing via PIT

This module aggregates and exports the top-level theorems corresponding to
P0, P1, P2, P3, P4, and P5 (Tasks T01–T20) of the research roadmap.
-/

namespace VerifiedDifferentialTesting

open Semantics Algebra HittingSet Verification OpenProblems

/-- **Root Theorem P0** (Sparse Program Equivalence via Universal Hitting Set):
    For any two `(d, s)`-bounded sparse arithmetic programs `P, Q` in `n` variables,
    semantic equivalence over all of `ℚ^n` is equivalent to agreement on the finite
    deterministic universal hitting set `hittingSet n d s`. -/
theorem main_differential_testing_complete {n d s : Nat}
    (P Q : Program n)
    (hP : IsBoundedSparse P d s)
    (hQ : IsBoundedSparse Q d s) :
    ProgramEquivalent P Q ↔
      ∀ x ∈ hittingSet n d s, eval P x = eval Q x :=
  differential_testing_complete P Q hP hQ

/-- **Root Theorem P0 (SLP / DAG Variant)**:
    Equivalence of `(d, s)`-bounded straight-line programs over `ℚ^n` is equivalent
    to agreement on `hittingSet n d s`. -/
theorem main_slp_differential_testing_complete {n d s : Nat}
    (S₁ S₂ : RootedSLP n)
    (hS₁ : IsBoundedSparseSLP S₁ d s)
    (hS₂ : IsBoundedSparseSLP S₂ d s) :
    SLPEquivalent S₁ S₂ ↔
      ∀ x ∈ hittingSet n d s, evalRootedSLP S₁ x = evalRootedSLP S₂ x :=
  slp_differential_testing_complete S₁ S₂ hS₁ hS₂

/-- **Efficiency & Lower-Bound Summary (P3 / T11, T12)**:
    Simultaneously packages the polynomial cardinality upper bound of `hittingSet n d s`
    and the universal linear-algebraic lower bound for any fixed non-adaptive hitting set. -/
theorem main_hittingSet_bounds (n d s : Nat) :
    (hittingSet n d s).length ≤ 4 * s ^ 3 * n * bitWidth d + 2 * s ∧
    (∀ H : List (Fin n → Rat),
      (∀ P Q : Program n, IsBoundedSparse P d s → IsBoundedSparse Q d s →
        (∀ x ∈ H, eval P x = eval Q x) → ProgramEquivalent P Q) →
      min (2 * s) ((d + 1) ^ n) ≤ H.length) :=
  ⟨hittingSet_length_le_poly n d s, fun H hH => hitting_set_lower_bound n d s H hH⟩

/-- **End-to-End Verified Tool & Certificate Summary (P4 / T13–T16)**:
    Combines total correctness of `verifyEquivalence` with soundness of the independent
    certificate checkers `checkEq` and `checkNeq`. -/
theorem main_end_to_end_verifier {n : Nat} (P Q : Program n) :
    ((verifyEquivalence P Q = .equivalent ↔ ProgramEquivalent P Q) ∧
     (∀ cert, checkEq P Q cert = true → ProgramEquivalent P Q) ∧
     (∀ cert, checkNeq P Q cert = true → ¬ ProgramEquivalent P Q)) :=
  ⟨verifyEquivalence_complete P Q, checkEq_sound P Q, checkNeq_sound P Q⟩

/-- **Structured Depth-4 Equivalence Theorem (P5 / T17–T20)**:
    For variable-partitioned depth-4 sum-of-products programs `P` (`k₁` terms) and `Q` (`k₂` terms)
    over `m` disjoint blocks of `b` variables with `(d, s)`-bounded factors, semantic equivalence
    over all of `ℚ^(m × b)` is equivalent to agreement on `structuredHittingSet m b d s (k₁ + k₂)`,
    whose size avoids the `s^m` expansion blowup and depends only logarithmically on `d + 1`. -/
theorem main_structured_depth4_complete {m b d s k₁ k₂ : Nat}
    (P : BlockSumOfProducts m b k₁)
    (Q : BlockSumOfProducts m b k₂)
    (hP : ∀ i j, IsBoundedSparse (P.factors i j) d s)
    (hQ : ∀ i j, IsBoundedSparse (Q.factors i j) d s) :
    (∀ x, evalBlockSOP P x = evalBlockSOP Q x) ↔
      ∀ x ∈ structuredHittingSet m b d s (k₁ + k₂), evalBlockSOP P x = evalBlockSOP Q x :=
  block_differential_testing_complete P Q hP hQ

end VerifiedDifferentialTesting
