import VerifiedDifferentialTesting.Verification.DifferentialTesting
import VerifiedDifferentialTesting.Verification.Certificate
import VerifiedDifferentialTesting.Verification.Correctness
import VerifiedDifferentialTesting.HittingSet.LowerBound
import VerifiedDifferentialTesting.HittingSet.UpperBound
import Tests.Examples

/-!
# Edge-Case & Regression Test Suite

Kernel-verified regressions covering boundary parameter regimes and structural cases:
1. `n = 0` (zero variables: constant equivalence, non-equivalence, certificate checks).
2. `n = 1` (univariate equivalences, certificates, and `(x + 1)(x - 1) = x^2 - 1`).
3. `d = 0` (constant polynomials in multiple variables; hitting-set length `2 * s`).
4. Zero polynomial identities (`0` vs `0 * x`, `(x - x) * y` vs `0`).
5. Repeated squaring SLP (`x ^ (2 ^ k)` in `k + 1` instructions: exponential degree `2 ^ k`,
   sparsity `1`, verified without DAG unfolding via `verifyEquivalenceSLP`).
6. Shared DAG SLP equivalence (`t = x + y; t + t` vs `2x + 2y`, and 1-variable shared DAG
   `r1 = x + x; r2 = r1 + r1` vs `4 * x`).
7. Budgeted verifier safety regressions (partial query budget stops with `.unknown`,
   sufficient budget succeeds with `.equivalent`).
8. Information-theoretic lower bound concrete instantiation (`hitting_set_lower_bound`
   and `exists_indistinguishable_pair_of_lt`).

Zero `sorry`, zero `axiom`, zero `native_decide`; pure Lean 4.36.0.
-/

namespace Tests.Regression

open VerifiedDifferentialTesting
open VerifiedDifferentialTesting.Semantics
open VerifiedDifferentialTesting.HittingSet
open VerifiedDifferentialTesting.Verification
open Tests.Examples

/-! ## Regression 1: Zero Variables (`n = 0`) -/

def zeroVarP : Semantics.Program 0 := .add (.const 3) (.const 4)
def zeroVarQ : Semantics.Program 0 := .const 7
def zeroVarR : Semantics.Program 0 := .const 8

theorem reg_n0_bounds : combinedBounds zeroVarP zeroVarQ = (0, 2) := rfl

theorem reg_n0_equiv : Semantics.ProgramEquivalent zeroVarP zeroVarQ := by
  intro x
  simp only [zeroVarP, zeroVarQ, Semantics.eval]
  grind

theorem reg_n0_verify : verifyEquivalence zeroVarP zeroVarQ = .equivalent :=
  (verifyEquivalence_complete zeroVarP zeroVarQ).mpr reg_n0_equiv

theorem reg_n0_cert_valid :
    (produceEqCertificate zeroVarP zeroVarQ).map (checkEq zeroVarP zeroVarQ) = some true := by
  rcases produceEqCertificate_of_equiv zeroVarP zeroVarQ reg_n0_equiv with ⟨cert, hprod, hchk⟩
  rw [hprod, Option.map_some, hchk]

def zeroVarNeqCert : NeqCertificate 0 :=
  { witness := Fin.elim0, valP := 7, valQ := 8 }

theorem reg_n0_neq_cert_valid :
    checkNeq zeroVarP zeroVarR zeroVarNeqCert = true := by
  unfold checkNeq zeroVarP zeroVarR zeroVarNeqCert
  simp only [Semantics.eval, Bool.and_eq_true, decide_eq_true_eq]
  grind

theorem reg_n0_not_equiv : ¬ Semantics.ProgramEquivalent zeroVarP zeroVarR :=
  checkNeq_sound zeroVarP zeroVarR zeroVarNeqCert reg_n0_neq_cert_valid

/-! ## Regression 2: Univariate Programs (`n = 1`) -/

def uniDoubleP : Semantics.Program 1 := .add (.var 0) (.var 0)
def uniDoubleQ : Semantics.Program 1 := .mul (.const 2) (.var 0)

theorem reg_n1_bounds : combinedBounds uniDoubleP uniDoubleQ = (1, 2) := rfl

theorem reg_n1_equiv : Semantics.ProgramEquivalent uniDoubleP uniDoubleQ := by
  intro x
  simp only [uniDoubleP, uniDoubleQ, Semantics.eval]
  grind

theorem reg_n1_verify : verifyEquivalence uniDoubleP uniDoubleQ = .equivalent :=
  (verifyEquivalence_complete uniDoubleP uniDoubleQ).mpr reg_n1_equiv

theorem reg_n1_cert_valid :
    (produceEqCertificate uniDoubleP uniDoubleQ).map (checkEq uniDoubleP uniDoubleQ) =
      some true := by
  rcases produceEqCertificate_of_equiv uniDoubleP uniDoubleQ reg_n1_equiv with ⟨cert, hprod, hchk⟩
  rw [hprod, Option.map_some, hchk]

def uniDiffSqP : Semantics.Program 1 :=
  .mul (.add (.var 0) (.const 1)) (.sub (.var 0) (.const 1))

def uniDiffSqQ : Semantics.Program 1 :=
  .sub (.mul (.var 0) (.var 0)) (.const 1)

theorem reg_n1_diffsq_equiv : Semantics.ProgramEquivalent uniDiffSqP uniDiffSqQ := by
  intro x
  simp only [uniDiffSqP, uniDiffSqQ, Semantics.eval]
  grind

theorem reg_n1_diffsq_verify : verifyEquivalence uniDiffSqP uniDiffSqQ = .equivalent :=
  (verifyEquivalence_complete uniDiffSqP uniDiffSqQ).mpr reg_n1_diffsq_equiv

/-! ## Regression 3: Constant Degree (`d = 0`, `n = 3`) -/

def degZeroP : Semantics.Program 3 := .add (.mul (.const 2) (.const 3)) (.const 1)
def degZeroQ : Semantics.Program 3 := .const 7

theorem reg_d0_bounds : combinedBounds degZeroP degZeroQ = (0, 2) := rfl

theorem reg_d0_hittingSet_length : (HittingSet.hittingSet 3 0 2).length = 4 := by
  rw [HittingSet.hittingSet_length_deg_zero]

theorem reg_d0_equiv : Semantics.ProgramEquivalent degZeroP degZeroQ := by
  intro x
  simp only [degZeroP, degZeroQ, Semantics.eval]
  grind

theorem reg_d0_verify : verifyEquivalence degZeroP degZeroQ = .equivalent :=
  (verifyEquivalence_complete degZeroP degZeroQ).mpr reg_d0_equiv

/-! ## Regression 4: Zero Polynomial Identities -/

def zeroPolyP1 : Semantics.Program 1 := .const 0
def zeroPolyQ1 : Semantics.Program 1 := .mul (.const 0) (.var 0)

theorem reg_zero_poly_1_equiv : Semantics.ProgramEquivalent zeroPolyP1 zeroPolyQ1 := by
  intro x
  simp only [zeroPolyP1, zeroPolyQ1, Semantics.eval]
  grind

theorem reg_zero_poly_1_verify : verifyEquivalence zeroPolyP1 zeroPolyQ1 = .equivalent :=
  (verifyEquivalence_complete zeroPolyP1 zeroPolyQ1).mpr reg_zero_poly_1_equiv

def zeroPolyP2 : Semantics.Program 2 := .mul (.sub (.var 0) (.var 0)) (.var 1)
def zeroPolyQ2 : Semantics.Program 2 := .const 0

theorem reg_zero_poly_2_equiv : Semantics.ProgramEquivalent zeroPolyP2 zeroPolyQ2 := by
  intro x
  simp only [zeroPolyP2, zeroPolyQ2, Semantics.eval]
  grind

theorem reg_zero_poly_2_verify : verifyEquivalence zeroPolyP2 zeroPolyQ2 = .equivalent :=
  (verifyEquivalence_complete zeroPolyP2 zeroPolyQ2).mpr reg_zero_poly_2_equiv

/-! ## Regression 5: Repeated Squaring SLP (`x ^ (2 ^ k)` in `k + 1` Instructions) -/

/-- Repeated squaring SLP body computing `r_0 = x_0, r_{j+1} = r_j * r_j = x_0 ^ (2 ^ (j + 1))`. -/
def repSquareBody : (k : Nat) → Semantics.SLP 1 (k + 1)
  | 0 => .snoc .nil (.var 0)
  | k + 1 => .snoc (repSquareBody k) (.mul (Fin.last k) (Fin.last k))

/-- Rooted repeated-squaring SLP computing `x_0 ^ (2 ^ k)` in `k + 1` instructions. -/
def repSquareSLP (k : Nat) : Semantics.RootedSLP 1 :=
  { len := k + 1, body := repSquareBody k, output := Fin.last k }

theorem inferBounds_repSquareBody (k : Nat) :
    inferBoundsSLP (repSquareBody k) (Fin.last k) = (2 ^ k, 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold repSquareBody
    simp only [inferBoundsSLP, inferBoundsSLPArray]
    have hsz : (inferBoundsSLPArray (repSquareBody k)).val.size = k + 1 :=
      (inferBoundsSLPArray (repSquareBody k)).property
    have hidx : (Fin.last (k + 1)).val = (inferBoundsSLPArray (repSquareBody k)).val.size := by
      simp [hsz]
    simp only [hidx, Array.getElem_push_eq, inferBoundsSLPInstr]
    have hprev :
        (inferBoundsSLPArray (repSquareBody k)).val[(Fin.last k).val]'(by
          rw [hsz]; exact (Fin.last k).isLt) = (2 ^ k, 1) := ih
    rw [hprev]
    simp only [Prod.mk.injEq, Nat.mul_one, and_true]
    rw [Nat.pow_succ, Nat.mul_two]

theorem reg_repSquare_bounds (k : Nat) :
    inferBoundsRootedSLP (repSquareSLP k) = (2 ^ k, 1) :=
  inferBounds_repSquareBody k

theorem reg_repSquare_k10 : inferBoundsRootedSLP (repSquareSLP 10) = (1024, 1) := rfl

/-- Naive linear-multiplication SLP computing `((x * x) * x) * x` in 4 instructions. -/
def linearPow4SLP : Semantics.RootedSLP 1 :=
  let s0 : Semantics.SLP 1 1 := .snoc .nil (.var 0)
  let s1 : Semantics.SLP 1 2 := .snoc s0 (.mul ⟨0, by decide⟩ ⟨0, by decide⟩)
  let s2 : Semantics.SLP 1 3 := .snoc s1 (.mul ⟨1, by decide⟩ ⟨0, by decide⟩)
  let s3 : Semantics.SLP 1 4 := .snoc s2 (.mul ⟨2, by decide⟩ ⟨0, by decide⟩)
  { len := 4, body := s3, output := ⟨3, by decide⟩ }

theorem reg_repSquare2_vs_linearPow4_equiv :
    Semantics.SLPEquivalent (repSquareSLP 2) linearPow4SLP := by
  intro x
  simp only [repSquareSLP, repSquareBody, linearPow4SLP, Semantics.evalRootedSLP,
    Semantics.evalSLP, Semantics.evalSLPInstr, Fin.last]
  grind

theorem reg_repSquare2_vs_linearPow4_verify :
    verifyEquivalenceSLP (repSquareSLP 2) linearPow4SLP = .equivalent :=
  (verifyEquivalenceSLP_complete (repSquareSLP 2) linearPow4SLP).mpr
    reg_repSquare2_vs_linearPow4_equiv

/-! ## Regression 6: Shared DAG SLP Equivalence -/

/-- 1-variable shared DAG SLP: `r0 = x`, `r1 = r0 + r0`, `r2 = r1 + r1` (computes `4 * x`). -/
def sharedQuadSLP1 : Semantics.RootedSLP 1 :=
  let s0 : Semantics.SLP 1 1 := .snoc .nil (.var 0)
  let s1 : Semantics.SLP 1 2 := .snoc s0 (.add ⟨0, by decide⟩ ⟨0, by decide⟩)
  let s2 : Semantics.SLP 1 3 := .snoc s1 (.add ⟨1, by decide⟩ ⟨1, by decide⟩)
  { len := 3, body := s2, output := ⟨2, by decide⟩ }

def directQuadSLP1 : Semantics.RootedSLP 1 :=
  let s0 : Semantics.SLP 1 1 := .snoc .nil (.const 4)
  let s1 : Semantics.SLP 1 2 := .snoc s0 (.var 0)
  let s2 : Semantics.SLP 1 3 := .snoc s1 (.mul ⟨0, by decide⟩ ⟨1, by decide⟩)
  { len := 3, body := s2, output := ⟨2, by decide⟩ }

theorem reg_shared_dag_1var_equiv :
    Semantics.SLPEquivalent sharedQuadSLP1 directQuadSLP1 := by
  intro x
  simp only [sharedQuadSLP1, directQuadSLP1, Semantics.evalRootedSLP,
    Semantics.evalSLP, Semantics.evalSLPInstr]
  grind

theorem reg_shared_dag_1var_verify :
    verifyEquivalenceSLP sharedQuadSLP1 directQuadSLP1 = .equivalent :=
  (verifyEquivalenceSLP_complete sharedQuadSLP1 directQuadSLP1).mpr reg_shared_dag_1var_equiv

/-- 2-variable shared DAG SLP: `r0 = x`, `r1 = y`, `r2 = r0 + r1`, `r3 = r2 + r2`. -/
def sharedSumDoubleSLP : Semantics.RootedSLP 2 :=
  let s0 : Semantics.SLP 2 1 := .snoc .nil (.var 0)
  let s1 : Semantics.SLP 2 2 := .snoc s0 (.var 1)
  let s2 : Semantics.SLP 2 3 := .snoc s1 (.add ⟨0, by decide⟩ ⟨1, by decide⟩)
  let s3 : Semantics.SLP 2 4 := .snoc s2 (.add ⟨2, by decide⟩ ⟨2, by decide⟩)
  { len := 4, body := s3, output := ⟨3, by decide⟩ }

/-- 2-variable expanded SLP: `2 * x + 2 * y`. -/
def expandedSumDoubleSLP : Semantics.RootedSLP 2 :=
  let s0 : Semantics.SLP 2 1 := .snoc .nil (.const 2)
  let s1 : Semantics.SLP 2 2 := .snoc s0 (.var 0)
  let s2 : Semantics.SLP 2 3 := .snoc s1 (.var 1)
  let s3 : Semantics.SLP 2 4 := .snoc s2 (.mul ⟨0, by decide⟩ ⟨1, by decide⟩)
  let s4 : Semantics.SLP 2 5 := .snoc s3 (.mul ⟨0, by decide⟩ ⟨2, by decide⟩)
  let s5 : Semantics.SLP 2 6 := .snoc s4 (.add ⟨3, by decide⟩ ⟨4, by decide⟩)
  { len := 6, body := s5, output := ⟨5, by decide⟩ }

theorem reg_shared_dag_2var_equiv :
    Semantics.SLPEquivalent sharedSumDoubleSLP expandedSumDoubleSLP := by
  intro x
  simp only [sharedSumDoubleSLP, expandedSumDoubleSLP, Semantics.evalRootedSLP,
    Semantics.evalSLP, Semantics.evalSLPInstr]
  grind

theorem reg_shared_dag_2var_verify :
    verifyEquivalenceSLP sharedSumDoubleSLP expandedSumDoubleSLP = .equivalent :=
  (verifyEquivalenceSLP_complete sharedSumDoubleSLP expandedSumDoubleSLP).mpr
    reg_shared_dag_2var_equiv

/-! ## Regression 7: Partial & Sufficient Query Budget Safety -/

private theorem scanPointsBudgeted_eq_unknown_of_lt {n : Nat}
    (evalA evalB : (Fin n → Rat) → Rat)
    (heq : ∀ x, evalA x = evalB x) (rem : Nat) (pts : List (Fin n → Rat))
    (hlt : rem < pts.length) :
    scanPointsBudgeted evalA evalB rem pts = .unknown "query budget exceeded" := by
  induction pts generalizing rem with
  | nil => simp at hlt
  | cons x xs ih =>
    cases rem with
    | zero => rfl
    | succ rem' =>
      simp only [scanPointsBudgeted, heq x, ↓reduceIte]
      simp only [List.length_cons] at hlt
      exact ih rem' (by omega)

private theorem scanPointsBudgeted_eq_equivalent_of_ge {n : Nat}
    (evalA evalB : (Fin n → Rat) → Rat)
    (heq : ∀ x, evalA x = evalB x) (rem : Nat) (pts : List (Fin n → Rat))
    (hle : pts.length ≤ rem) :
    scanPointsBudgeted evalA evalB rem pts = .equivalent := by
  induction pts generalizing rem with
  | nil => cases rem <;> rfl
  | cons x xs ih =>
    cases rem with
    | zero =>
      simp only [List.length_cons] at hle
      omega
    | succ rem' =>
      simp only [scanPointsBudgeted, heq x, ↓reduceIte]
      simp only [List.length_cons] at hle
      exact ih rem' (by omega)

theorem reg_partial_query_budget_unknown :
    verifyEquivalenceBudgeted { maxQueries := 3, maxPrimes := 100, maxCoordBits := 100 }
      uniDoubleP uniDoubleQ = .unknown "query budget exceeded" := by
  unfold verifyEquivalenceBudgeted
  rw [reg_n1_bounds]
  dsimp only
  split
  · rename_i h; rw [primeCount_1_1_4] at h; omega
  · split
    · rename_i h; rw [pMax_1_1_2] at h; omega
    · apply scanPointsBudgeted_eq_unknown_of_lt _ _ reg_n1_equiv
      rw [generateHittingSet_length, HittingSet.hittingSet_length, primeCount_1_1_4]
      omega

theorem reg_sufficient_budget_equivalent :
    verifyEquivalenceBudgeted { maxQueries := 100, maxPrimes := 100, maxCoordBits := 100 }
      uniDoubleP uniDoubleQ = .equivalent := by
  unfold verifyEquivalenceBudgeted
  rw [reg_n1_bounds]
  dsimp only
  split
  · rename_i h; rw [primeCount_1_1_4] at h; omega
  · split
    · rename_i h; rw [pMax_1_1_2] at h; omega
    · apply scanPointsBudgeted_eq_equivalent_of_ge _ _ reg_n1_equiv
      rw [generateHittingSet_length, HittingSet.hittingSet_length, primeCount_1_1_4]
      omega

/-! ## Regression 8: Concrete Lower Bound Instantiation (T12) -/

theorem reg_lower_bound_n2_d1_s2 (H : List (Fin 2 → Rat))
    (hcomplete : ∀ P Q : Semantics.Program 2,
      Algebra.IsBoundedSparse P 1 2 → Algebra.IsBoundedSparse Q 1 2 →
      (∀ x ∈ H, Semantics.eval P x = Semantics.eval Q x) →
      Semantics.ProgramEquivalent P Q) :
    4 ≤ H.length := by
  have h := HittingSet.hitting_set_lower_bound 2 1 2 H hcomplete
  simpa using h

theorem reg_single_point_insufficient :
    ∃ P Q : Semantics.Program 2,
      Algebra.IsBoundedSparse P 1 2 ∧
      Algebra.IsBoundedSparse Q 1 2 ∧
      (∀ x ∈ ([fun _ => (1 : Rat)] : List (Fin 2 → Rat)),
        Semantics.eval P x = Semantics.eval Q x) ∧
      ¬ Semantics.ProgramEquivalent P Q :=
  HittingSet.exists_indistinguishable_pair_of_lt 2 1 2 [fun _ => 1] (by decide)

end Tests.Regression
