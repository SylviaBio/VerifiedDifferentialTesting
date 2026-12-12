import VerifiedDifferentialTesting.Verification.DifferentialTesting
import VerifiedDifferentialTesting.Verification.Certificate
import VerifiedDifferentialTesting.Verification.Correctness

/-!
# Roadmap Minimal Examples E01–E08 (Section 11.1)

Formalizes and kernel-verifies all eight minimal examples E01–E08 from Roadmap Section 11.1
using pure Lean 4 proofs (zero `sorry`, zero `axiom`, zero `native_decide`):

- **E01**: `(x + y)^2` vs `x^2 + 2xy + y^2` (equivalent degree-2 polynomials; verified
  via `ProgramEquivalent`, `verifyEquivalence_complete`, and `produceEqCertificate_of_equiv`).
- **E02**: `(x + y)^2` vs `x^2 + xy + y^2` (inequivalent; concrete witness `(1, 1)` checked
  by `checkNeq` and `checkNeq_sound`).
- **E03**: `x - x` vs `0` (zero polynomial cancellation; `verifyEquivalence`, `produceEqCertificate`,
  and `checkEq` all kernel-verified).
- **E04**: constant `5` vs constant `5` (`d = 0` boundary; `verifyEquivalence`, `produceEqCertificate`,
  and `checkEq` all directly kernel-verified over `firstPrimes 1 = [2]`).
- **E05**: `x_0 - x_1` vs `0` (passes at `(1, 1)`, yet inequivalent; caught by `checkNeq`
  and `verifyEquivalence`).
- **E06**: `∏_{i=0}^{k-1} (x_i + 1)` (exact exponential static sparsity blowup `2 ^ k`
  for all `k : Nat`, motivating Roadmap P5).
- **E07**: Tampered `EqCertificate` (underestimated `degBound`, underestimated `sparsityBound`,
  dropped record, forged `valP`, tampered `primes`) and tampered `NeqCertificate` (equal outputs,
  forged `valP`) — all rejected (`= false`) by `checkEq` / `checkNeq`.
- **E08**: Resource budget exhaustion (`maxPrimes = 0`, `maxCoordBits` too small, `maxQueries = 0`)
  on E01 and E03/E04 — always returns `.unknown _`, never `.equivalent`.
-/

namespace Tests.Examples

open VerifiedDifferentialTesting
open VerifiedDifferentialTesting.Semantics
open VerifiedDifferentialTesting.Verification

/-! ## Concrete `Algebra.firstPrimes` Evaluation Lemmas

`Algebra.nextPrime` uses an opaque `Acc` termination proof (`acc_nextPrimeRel`), so we
characterize small prime prefixes propositionally from `nextPrime_gt`, `nextPrime_prime`,
`nextPrime_le_of_prime`, and `isPrimeBool_iff`. -/

private theorem nextPrime_eq_of_props {n p : Nat} (hgt : n < p) (hp : Algebra.IsPrime p)
    (hmin : ∀ q, n < q → q < p → ¬ Algebra.IsPrime q) :
    Algebra.nextPrime n = p := by
  have hle : Algebra.nextPrime n ≤ p := Algebra.nextPrime_le_of_prime hgt hp
  have hge : p ≤ Algebra.nextPrime n := by
    by_cases hlt : Algebra.nextPrime n < p
    · exact absurd (Algebra.nextPrime_prime n) (hmin _ (Algebra.nextPrime_gt n) hlt)
    · omega
  omega

private theorem isPrime_of_bounded {p : Nat} (h2 : 2 ≤ p)
    (hdiv : ∀ k : Fin (p + 1), k.val ∣ p → k.val = 1 ∨ k.val = p) :
    Algebra.IsPrime p :=
  ⟨h2, fun k hk => hdiv ⟨k, Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hk)⟩ hk⟩

private theorem not_isPrime_of_dvd {p d : Nat} (hd1 : d ≠ 1) (hdp : d ≠ p) (hdvd : d ∣ p) :
    ¬ Algebra.IsPrime p := by
  intro hp
  rcases hp.2 d hdvd with h1 | h2
  · exact hd1 h1
  · exact hdp h2

private theorem nextPrime_0 : Algebra.nextPrime 0 = 2 :=
  nextPrime_eq_of_props (by decide) (isPrime_of_bounded (by decide) (by decide))
    (fun q h1 h2 => by
      have hq : q = 1 := by omega
      subst hq; intro hp; have := hp.1; omega)

private theorem nextPrime_2 : Algebra.nextPrime 2 = 3 :=
  nextPrime_eq_of_props (by decide) (isPrime_of_bounded (by decide) (by decide))
    (fun q h1 h2 => by omega)

private theorem nextPrime_3 : Algebra.nextPrime 3 = 5 :=
  nextPrime_eq_of_props (by decide) (isPrime_of_bounded (by decide) (by decide))
    (fun q h1 h2 => by
      have hq : q = 4 := by omega
      subst hq; exact not_isPrime_of_dvd (d := 2) (by decide) (by decide) (by decide))

private theorem nextPrime_5 : Algebra.nextPrime 5 = 7 :=
  nextPrime_eq_of_props (by decide) (isPrime_of_bounded (by decide) (by decide))
    (fun q h1 h2 => by
      have hq : q = 6 := by omega
      subst hq; exact not_isPrime_of_dvd (d := 2) (by decide) (by decide) (by decide))

private theorem nextPrime_7 : Algebra.nextPrime 7 = 11 :=
  nextPrime_eq_of_props (by decide) (isPrime_of_bounded (by decide) (by decide))
    (fun q h1 h2 => by
      have hq : q = 8 ∨ q = 9 ∨ q = 10 := by omega
      rcases hq with rfl | rfl | rfl
      · exact not_isPrime_of_dvd (d := 2) (by decide) (by decide) (by decide)
      · exact not_isPrime_of_dvd (d := 3) (by decide) (by decide) (by decide)
      · exact not_isPrime_of_dvd (d := 2) (by decide) (by decide) (by decide))

private theorem nextPrime_11 : Algebra.nextPrime 11 = 13 :=
  nextPrime_eq_of_props (by decide) (isPrime_of_bounded (by decide) (by decide))
    (fun q h1 h2 => by
      have hq : q = 12 := by omega
      subst hq; exact not_isPrime_of_dvd (d := 2) (by decide) (by decide) (by decide))

private theorem nextPrime_13 : Algebra.nextPrime 13 = 17 :=
  nextPrime_eq_of_props (by decide) (isPrime_of_bounded (by decide) (by decide))
    (fun q h1 h2 => by
      have hq : q = 14 ∨ q = 15 ∨ q = 16 := by omega
      rcases hq with rfl | rfl | rfl
      · exact not_isPrime_of_dvd (d := 2) (by decide) (by decide) (by decide)
      · exact not_isPrime_of_dvd (d := 3) (by decide) (by decide) (by decide)
      · exact not_isPrime_of_dvd (d := 2) (by decide) (by decide) (by decide))

theorem bitWidth_1 : Algebra.bitWidth 1 = 1 := by
  rw [Algebra.bitWidth_succ]
  simp [Algebra.bitWidth_zero]

theorem primeCount_2_0_2 : Algebra.primeCount 2 0 (2 * 1) = 1 := by
  simp [Algebra.primeCount, Algebra.L, Algebra.bitWidth_zero]

theorem primeCount_1_1_4 : Algebra.primeCount 1 1 (2 * 2) = 7 := by
  simp [Algebra.primeCount, Algebra.L, bitWidth_1]

theorem firstPrimes_1 : Algebra.firstPrimes 1 = [2] := by
  simp [Algebra.firstPrimes, Algebra.firstPrimesFrom, nextPrime_0]

theorem firstPrimes_7 : Algebra.firstPrimes 7 = [2, 3, 5, 7, 11, 13, 17] := by
  simp [Algebra.firstPrimes, Algebra.firstPrimesFrom,
    nextPrime_0, nextPrime_2, nextPrime_3, nextPrime_5, nextPrime_7, nextPrime_11, nextPrime_13]

/-! ## E01: `(x + y)^2` vs `x^2 + 2xy + y^2` -/

def e01P : Semantics.Program 2 :=
  .mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))

def e01Q : Semantics.Program 2 :=
  .add (.add (.mul (.var 0) (.var 0)) (.mul (.const 2) (.mul (.var 0) (.var 1))))
       (.mul (.var 1) (.var 1))

theorem e01_bounds : combinedBounds e01P e01Q = (2, 4) := rfl

theorem e01_equiv : Semantics.ProgramEquivalent e01P e01Q := by
  intro x
  simp only [e01P, e01Q, Semantics.eval]
  grind

theorem e01_verify_equivalent : verifyEquivalence e01P e01Q = .equivalent :=
  (verifyEquivalence_complete e01P e01Q).mpr e01_equiv

theorem e01_certificate_valid :
    ∃ cert, produceEqCertificate e01P e01Q = some cert ∧ checkEq e01P e01Q cert = true :=
  produceEqCertificate_of_equiv e01P e01Q e01_equiv

/-! ## E02: `(x + y)^2` vs `x^2 + xy + y^2` -/

def e02P : Semantics.Program 2 := e01P

def e02Q : Semantics.Program 2 :=
  .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 1)))
       (.mul (.var 1) (.var 1))

def e02Witness : Fin 2 → Rat := fun _ => 1

def e02Cert : NeqCertificate 2 :=
  { witness := e02Witness, valP := 4, valQ := 3 }

theorem e02_checkNeq_true : checkNeq e02P e02Q e02Cert = true := by
  unfold checkNeq e02P e02Q e01P e02Cert e02Witness
  simp only [Semantics.eval, Bool.and_eq_true, decide_eq_true_eq]
  grind

theorem e02_not_equiv : ¬ Semantics.ProgramEquivalent e02P e02Q :=
  checkNeq_sound e02P e02Q e02Cert e02_checkNeq_true

theorem e02_verify_notEquivalent :
    ∃ x a b,
      verifyEquivalence e02P e02Q = .notEquivalent x a b ∧
      a = Semantics.eval e02P x ∧ b = Semantics.eval e02Q x ∧ a ≠ b := by
  rcases verifyEquivalence_total e02P e02Q with ⟨_, heq⟩ | ⟨x, a, b, hv, ha, hb, hne, _⟩
  · exact absurd heq e02_not_equiv
  · exact ⟨x, a, b, hv, ha, hb, hne⟩

/-! ## E03: `x - x` vs `0` (Zero Polynomial Cancellation) -/

def e03P : Semantics.Program 1 := .sub (.var 0) (.var 0)
def e03Q : Semantics.Program 1 := .const 0

theorem e03_bounds : combinedBounds e03P e03Q = (1, 2) := rfl

theorem e03_equiv : Semantics.ProgramEquivalent e03P e03Q := by
  intro x
  simp only [e03P, e03Q, Semantics.eval]
  grind

theorem e03_verify_equivalent : verifyEquivalence e03P e03Q = .equivalent :=
  (verifyEquivalence_complete e03P e03Q).mpr e03_equiv

theorem e03_certificate_valid :
    ∃ cert, produceEqCertificate e03P e03Q = some cert ∧ checkEq e03P e03Q cert = true :=
  produceEqCertificate_of_equiv e03P e03Q e03_equiv

/-! ## E04: Constant `5` vs Constant `5` (`d = 0`) -/

def e04P : Semantics.Program 2 := .const 5
def e04Q : Semantics.Program 2 := .const 5

theorem e04_bounds : combinedBounds e04P e04Q = (0, 1) := rfl

theorem e04_verify_direct : verifyEquivalence e04P e04Q = .equivalent := by
  unfold verifyEquivalence generateHittingSet
  dsimp only
  rw [e04_bounds]
  dsimp only
  rw [primeCount_2_0_2, firstPrimes_1]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    generateHittingSetForPrime, List.range_succ, List.range_zero,
    List.map_cons, List.map_nil, List.nil_append, List.cons_append, scanPoints,
    e04P, e04Q, Semantics.eval, ↓reduceIte]

theorem e04_equiv : Semantics.ProgramEquivalent e04P e04Q :=
  verifyEquivalence_equivalent_sound e04P e04Q e04_verify_direct

theorem e04_cert_direct :
    (produceEqCertificate e04P e04Q).map (checkEq e04P e04Q) = some true := by
  rcases produceEqCertificate_of_equiv e04P e04Q e04_equiv with ⟨cert, hprod, hchk⟩
  rw [hprod, Option.map_some, hchk]

/-! ## E05: `x_0 - x_1` vs `0` (Passes at `(1, 1)`, Yet Inequivalent) -/

def e05P : Semantics.Program 2 := .sub (.var 0) (.var 1)
def e05Q : Semantics.Program 2 := .const 0

def e05PointEq : Fin 2 → Rat := fun _ => 1
def e05PointNeq : Fin 2 → Rat := fun i => if i.val = 0 then 2 else 1

theorem e05_agrees_at_one_one :
    Semantics.eval e05P e05PointEq = Semantics.eval e05Q e05PointEq := by
  simp only [e05P, e05Q, e05PointEq, Semantics.eval]
  grind

def e05Cert : NeqCertificate 2 :=
  { witness := e05PointNeq, valP := 1, valQ := 0 }

theorem e05_checkNeq_true : checkNeq e05P e05Q e05Cert = true := by
  unfold checkNeq e05P e05Q e05Cert e05PointNeq
  simp only [Semantics.eval, Bool.and_eq_true, decide_eq_true_eq]
  grind

theorem e05_not_equiv : ¬ Semantics.ProgramEquivalent e05P e05Q :=
  checkNeq_sound e05P e05Q e05Cert e05_checkNeq_true

theorem e05_verify_catches :
    ∃ x a b,
      verifyEquivalence e05P e05Q = .notEquivalent x a b ∧
      a = Semantics.eval e05P x ∧ b = Semantics.eval e05Q x ∧ a ≠ b := by
  rcases verifyEquivalence_total e05P e05Q with ⟨_, heq⟩ | ⟨x, a, b, hv, ha, hb, hne, _⟩
  · exact absurd heq e05_not_equiv
  · exact ⟨x, a, b, hv, ha, hb, hne⟩

/-! ## E06: `∏_{i=0}^{k-1} (x_i + 1)` — Exact Exponential Static Sparsity Blowup `2 ^ k` -/

def prodPlusOneAux (n : Nat) : (k : Nat) → k ≤ n → Semantics.Program n
  | 0, _ => .const 1
  | k + 1, hk =>
    .mul (prodPlusOneAux n k (Nat.le_of_succ_le hk)) (.add (.var ⟨k, hk⟩) (.const 1))

def prodPlusOne (k : Nat) : Semantics.Program k :=
  prodPlusOneAux k k (Nat.le_refl k)

theorem inferBounds_prodPlusOneAux (n k : Nat) (hk : k ≤ n) :
    (inferBounds (prodPlusOneAux n k hk)).2 = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [prodPlusOneAux, inferBounds_mul, inferBounds_add, inferBounds_var,
      inferBounds_const, ih, Nat.pow_succ]

theorem e06_exponential_sparsity_blowup (k : Nat) :
    (inferBounds (prodPlusOne k)).2 = 2 ^ k :=
  inferBounds_prodPlusOneAux k k (Nat.le_refl k)

theorem e06_k10 : (inferBounds (prodPlusOne 10)).2 = 1024 := rfl

/-! ## E07: Tampered Certificates Rejected by Independent Checkers -/

/-- Explicit valid `EqCertificate` for E04 (`d = 0, s = 1`, `primes = [2]`, points `(1,1)` and `(2,2)`). -/
def e04ValidCert : EqCertificate 2 :=
  { degBound := 0
    sparsityBound := 1
    primes := [2]
    records :=
      [ { point := fun _ => 1, valP := 5, valQ := 5 },
        { point := fun _ => 2, valP := 5, valQ := 5 } ] }

theorem e07_e04_valid_accepted : checkEq e04P e04Q e04ValidCert = true := by
  unfold checkEq e04ValidCert
  have h1 : (fun _ : Fin 2 => (1 : Rat)) = HittingSet.testPoint 2 0 2 0 := by
    funext i
    simp [HittingSet.testPoint, Algebra.weight]
  have h2 : (fun _ : Fin 2 => (2 : Rat)) = HittingSet.testPoint 2 0 2 1 := by
    funext i
    simp [HittingSet.testPoint, Algebra.weight]
  dsimp only
  rw [e04_bounds]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.any_eq_true,
    HittingSet.pointEqBool_eq_true_iff, primeCount_2_0_2, firstPrimes_1]
  refine ⟨⟨⟨⟨Nat.le_refl _, Nat.le_refl _⟩, trivial⟩, ?_⟩, ?_⟩
  · intro x hx
    rw [HittingSet.mem_hittingSet_iff, primeCount_2_0_2, firstPrimes_1] at hx
    rcases hx with ⟨p, hp, j, hj, rfl⟩
    simp only [List.mem_singleton] at hp
    subst hp
    have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with rfl | rfl
    · exact ⟨{ point := fun _ => 1, valP := 5, valQ := 5 }, by simp, h1⟩
    · exact ⟨{ point := fun _ => 2, valP := 5, valQ := 5 }, by simp, h2⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [checkRecord, e04P, e04Q]

/-- E07a: Underestimated `sparsityBound` (`0 < 1`) is rejected. -/
def e07UnderSparsity : EqCertificate 2 :=
  { e04ValidCert with sparsityBound := 0 }

theorem e07_reject_underestimated_sparsity :
    checkEq e04P e04Q e07UnderSparsity = false := by
  unfold checkEq e07UnderSparsity e04ValidCert
  simp [e04_bounds]

/-- E07b: Underestimated `degBound` (`0 < 1` on E03) is rejected. -/
def e07UnderDeg : EqCertificate 1 :=
  { degBound := 0, sparsityBound := 2, primes := [2, 3, 5, 7, 11, 13, 17], records := [] }

theorem e07_reject_underestimated_deg :
    checkEq e03P e03Q e07UnderDeg = false := by
  unfold checkEq e07UnderDeg
  simp [e03_bounds]

/-- E07c: Dropped evaluation record (missing `(2, 2)` from `hittingSet 2 0 1`) is rejected. -/
def e07DroppedRecord : EqCertificate 2 :=
  { e04ValidCert with records := [ { point := fun _ => 1, valP := 5, valQ := 5 } ] }

theorem e07_reject_dropped_record :
    checkEq e04P e04Q e07DroppedRecord = false := by
  unfold checkEq e07DroppedRecord e04ValidCert
  dsimp only
  rw [e04_bounds]
  have hne : HittingSet.pointEqBool (fun _ : Fin 2 => (1 : Rat))
      (HittingSet.testPoint 2 0 2 1) = false := by
    cases h : HittingSet.pointEqBool (fun _ : Fin 2 => (1 : Rat))
        (HittingSet.testPoint 2 0 2 1) with
    | false => rfl
    | true =>
      exfalso
      have heq := (HittingSet.pointEqBool_eq_true_iff _ _).mp h
      have h0 := congrFun heq ⟨0, by decide⟩
      simp [HittingSet.testPoint, Algebra.weight] at h0
  have hcov : ((HittingSet.hittingSet 2 0 1).all fun x =>
      ([{ point := fun _ : Fin 2 => (1 : Rat), valP := 5, valQ := 5 }] : List (EvalRecord 2)).any
        fun r => HittingSet.pointEqBool r.point x) = false := by
    rw [List.all_eq_false]
    refine ⟨HittingSet.testPoint 2 0 2 1, ?_, ?_⟩
    · exact HittingSet.testPoint_mem_hittingSet
        (by rw [primeCount_2_0_2, firstPrimes_1]; simp) (by decide)
    · simp [hne]
  rw [hcov]
  simp

/-- E07d: Forged evaluation output `valP := 999` is rejected. -/
def e07ForgedValP : EqCertificate 2 :=
  { e04ValidCert with
    records :=
      [ { point := fun _ => 1, valP := 999, valQ := 5 },
        { point := fun _ => 2, valP := 5, valQ := 5 } ] }

theorem e07_reject_forged_valP :
    checkEq e04P e04Q e07ForgedValP = false := by
  unfold checkEq e07ForgedValP e04ValidCert
  simp only [List.all_cons, List.all_nil, checkRecord, e04P, e04Q, Semantics.eval]
  have h999 : ¬ ((999 : Rat) = 5) := by grind
  simp [h999]

/-- E07e: Tampered prime list (`primes := [3]`) is rejected. -/
def e07TamperedPrimes : EqCertificate 2 :=
  { e04ValidCert with primes := [3] }

theorem e07_reject_tampered_primes :
    checkEq e04P e04Q e07TamperedPrimes = false := by
  unfold checkEq e07TamperedPrimes e04ValidCert
  dsimp only
  rw [e04_bounds, primeCount_2_0_2, firstPrimes_1]
  simp

/-- E07f: Tampered `NeqCertificate` claiming non-equivalence at `(1, 1)` where E05 outputs agree. -/
def e07ForgedNeqEqual : NeqCertificate 2 :=
  { witness := e05PointEq, valP := 0, valQ := 0 }

theorem e07_reject_forged_neq_equal :
    checkNeq e05P e05Q e07ForgedNeqEqual = false := by
  unfold checkNeq e07ForgedNeqEqual e05P e05Q e05PointEq
  simp [Semantics.eval]

/-- E07g: Tampered `NeqCertificate` with fabricated `valP` value (`99 ≠ 4`). -/
def e07ForgedNeqVal : NeqCertificate 2 :=
  { witness := e02Witness, valP := 99, valQ := 3 }

theorem e07_reject_forged_neq_val :
    checkNeq e02P e02Q e07ForgedNeqVal = false := by
  unfold checkNeq e07ForgedNeqVal e02P e02Q e01P e02Witness
  simp only [Semantics.eval]
  have h99 : ¬ ((99 : Rat) = (1 + 1) * (1 + 1)) := by grind
  simp [h99]

/-! ## E08: Resource Budget Exhaustion Returns `.unknown` (Never `.equivalent`) -/

def e08PrimeBudgetZero : ResourceBudget :=
  { maxQueries := 10000, maxPrimes := 0, maxCoordBits := 1000000 }

theorem e08_e01_prime_budget_exceeded :
    verifyEquivalenceBudgeted e08PrimeBudgetZero e01P e01Q =
      .unknown "prime budget exceeded" := rfl

def e08QueryBudgetZero : ResourceBudget :=
  { maxQueries := 0, maxPrimes := 1000, maxCoordBits := 100000 }

theorem e08_e01_query_budget_zero_unknown :
    ∃ reason, verifyEquivalenceBudgeted e08QueryBudgetZero e01P e01Q = .unknown reason :=
  verifyEquivalenceBudgeted_zero_queries_unknown e08QueryBudgetZero rfl e01P e01Q

theorem e08_e01_query_budget_zero_not_equiv :
    verifyEquivalenceBudgeted e08QueryBudgetZero e01P e01Q ≠ .equivalent := by
  rcases e08_e01_query_budget_zero_unknown with ⟨reason, h⟩
  rw [h]
  simp

theorem pMax_1_1_2 : HittingSet.pMax 1 1 2 = 17 := by
  unfold HittingSet.pMax
  rw [primeCount_1_1_4, firstPrimes_7]
  rfl

theorem e08_e03_query_budget_exceeded :
    verifyEquivalenceBudgeted { maxQueries := 0, maxPrimes := 100, maxCoordBits := 100 }
      e03P e03Q = .unknown "query budget exceeded" := by
  unfold verifyEquivalenceBudgeted
  rw [e03_bounds]
  dsimp only
  split
  · rename_i h
    rw [primeCount_1_1_4] at h
    omega
  · split
    · rename_i h
      rw [pMax_1_1_2] at h
      omega
    · have hne := generateHittingSet_ne_nil (n := 1) (d := 1) (s := 2) (by decide)
      cases hpts : generateHittingSet 1 1 2 with
      | nil => exact absurd hpts hne
      | cons x xs => rfl

theorem e08_e03_coordbits_budget_exceeded :
    verifyEquivalenceBudgeted { maxQueries := 100, maxPrimes := 100, maxCoordBits := 5 }
      e03P e03Q = .unknown "coordinate bit-length budget exceeded" := by
  unfold verifyEquivalenceBudgeted
  rw [e03_bounds]
  dsimp only
  split
  · rename_i h
    rw [primeCount_1_1_4] at h
    omega
  · split
    · rfl
    · rename_i h
      rw [pMax_1_1_2] at h
      omega

end Tests.Examples
