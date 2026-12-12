import VerifiedDifferentialTesting.Verification.DifferentialTesting
import VerifiedDifferentialTesting.HittingSet.Completeness

/-!
# Machine-Checkable Certificates & Independent Checkers (Roadmap Task T16)

Defines concrete, self-contained, independently checkable equivalence and non-equivalence
certificates (`EqCertificate`, `NeqCertificate`), certificate producers (`produceEqCertificate`,
`produceNeqCertificate`), and independent Boolean checkers (`checkEq`, `checkNeq`),
together with kernel-verified soundness and producer-validity theorems:

- `checkEq_sound`: `checkEq P Q cert = true → Semantics.ProgramEquivalent P Q`
- `checkNeq_sound`: `checkNeq P Q cert = true → ¬ Semantics.ProgramEquivalent P Q`
- `produceEqCertificate_valid`: `produceEqCertificate P Q = some cert → checkEq P Q cert = true`
- `produceNeqCertificate_valid`: `produceNeqCertificate P Q = some cert → checkNeq P Q cert = true`
- `produceEqCertificate_of_equiv` / `produceNeqCertificate_of_not_equiv`: completeness of
  certificate generation for equivalent / inequivalent program pairs.

## Trusted Computing Base (TCB) Analysis

To trust a verified result `ProgramEquivalent P Q` (resp. `¬ ProgramEquivalent P Q`)
established by executing `checkEq P Q cert = true` (resp. `checkNeq P Q cert = true`),
one needs to trust ONLY:
1. **The Lean 4 Kernel** checking the formal proofs of `checkEq_sound` and `checkNeq_sound`
   (zero `sorry`, zero `axiom`, zero `native_decide`; only standard axioms `propext`,
   `Classical.choice`, `Quot.sound`).
2. **The Semantic Definitions**: `Semantics.Program`, `Semantics.eval`, and
   `Semantics.ProgramEquivalent`.
3. **The Independent Checker Definitions**: `checkEq` (which calls `combinedBounds`,
   `Algebra.firstPrimes`, `Algebra.primeCount`, `HittingSet.hittingSet`,
   `HittingSet.pointEqBool`, and `Semantics.eval`) and `checkNeq` (which calls ONLY
   `Semantics.eval` and rational equality).

Explicitly **OUTSIDE the TCB**:
- Any untrusted or optimized certificate producer (`produceEqCertificate`,
  `produceNeqCertificate`, external solvers, GPU/parallel evaluators, or fast hitting-set
  generators such as `generateHittingSet`).
- A forged certificate with underestimated degree/sparsity bounds, truncated or altered
  prime lists, omitted hitting-set points, or fabricated evaluation outputs is
  unconditionally rejected by `checkEq` / `checkNeq`.

Zero external dependencies: pure Lean 4.36.0 (`Init` and `Std`).
-/

namespace VerifiedDifferentialTesting.Verification

open VerifiedDifferentialTesting.Semantics
open VerifiedDifferentialTesting.Algebra
open VerifiedDifferentialTesting.HittingSet

/-! ## Section 1: Certificate Data Structures -/

/-- A single point evaluation record witnessing the outputs of `P` and `Q` at `point`. -/
structure EvalRecord (n : Nat) where
  point : Fin n → Rat
  valP : Rat
  valQ : Rat

/-- Self-contained, independently checkable equivalence certificate for `P` and `Q` over `Rat^n`. -/
structure EqCertificate (n : Nat) where
  degBound : Nat
  sparsityBound : Nat
  primes : List Nat
  records : List (EvalRecord n)

/-- Self-contained, independently checkable non-equivalence (counterexample) certificate
    for `P` and `Q` over `Rat^n`. -/
structure NeqCertificate (n : Nat) where
  witness : Fin n → Rat
  valP : Rat
  valQ : Rat

/-! ## Section 2: Certificate Producers -/

/-- Helper scanning a list of test points and recording exact evaluations while all match. -/
def buildEqRecords {n : Nat} (P Q : Semantics.Program n) :
    List (Fin n → Rat) → Option (List (EvalRecord n))
  | [] => some []
  | x :: xs =>
    let valP := Semantics.eval P x
    let valQ := Semantics.eval Q x
    if valP = valQ then
      match buildEqRecords P Q xs with
      | some rest => some ({ point := x, valP := valP, valQ := valQ } :: rest)
      | none => none
    else
      none

/-- **T16 (Equivalence Certificate Producer)**:
    Produces an `EqCertificate n` iff `P` and `Q` agree on every point of
    `generateHittingSet n d s` for `(d, s) := combinedBounds P Q`. -/
def produceEqCertificate {n : Nat} (P Q : Semantics.Program n) : Option (EqCertificate n) :=
  let (d, s) := combinedBounds P Q
  let ps := Algebra.firstPrimes (Algebra.primeCount n d (2 * s))
  let pts := generateHittingSet n d s
  match buildEqRecords P Q pts with
  | some recs =>
    some { degBound := d, sparsityBound := s, primes := ps, records := recs }
  | none => none

/-- **T16 (Non-Equivalence Certificate Producer)**:
    Produces a `NeqCertificate n` iff `verifyEquivalence P Q` finds a distinguishing witness. -/
def produceNeqCertificate {n : Nat} (P Q : Semantics.Program n) : Option (NeqCertificate n) :=
  match verifyEquivalence P Q with
  | .notEquivalent x valP valQ =>
    some { witness := x, valP := valP, valQ := valQ }
  | _ => none

/-! ## Section 3: Independent Checkers (`checkEq` & `checkNeq`) -/

/-- Independently verify a single `EvalRecord` by re-evaluating both `P` and `Q`. -/
def checkRecord {n : Nat} (P Q : Semantics.Program n) (r : EvalRecord n) : Bool :=
  let evalP := Semantics.eval P r.point
  let evalQ := Semantics.eval Q r.point
  decide (r.valP = evalP) && decide (r.valQ = evalQ) && decide (r.valP = r.valQ)

/-- **T16 (Independent Equivalence Certificate Checker)**:
    1. Rejects underestimated degree or sparsity bounds against `combinedBounds P Q`.
    2. Rejects tampered or truncated prime lists against `Algebra.firstPrimes`.
    3. Rejects certificates omitting any point in `HittingSet.hittingSet n cert.degBound cert.sparsityBound`.
    4. Re-evaluates `P` and `Q` on EVERY record and rejects forged or disagreeing outputs. -/
def checkEq {n : Nat} (P Q : Semantics.Program n) (cert : EqCertificate n) : Bool :=
  let (d₀, s₀) := combinedBounds P Q
  let boundsOk := decide (d₀ ≤ cert.degBound) && decide (s₀ ≤ cert.sparsityBound)
  let primesOk :=
    cert.primes == Algebra.firstPrimes (Algebra.primeCount n cert.degBound (2 * cert.sparsityBound))
  let coverageOk :=
    (HittingSet.hittingSet n cert.degBound cert.sparsityBound).all (fun x =>
      cert.records.any (fun r => HittingSet.pointEqBool r.point x))
  let recordsOk := cert.records.all (checkRecord P Q)
  boundsOk && primesOk && coverageOk && recordsOk

/-- **T16 (Independent Non-Equivalence Certificate Checker)**:
    Re-evaluates `P` and `Q` at `cert.witness` and checks that `cert.valP` and `cert.valQ`
    match the actual evaluations and are distinct. -/
def checkNeq {n : Nat} (P Q : Semantics.Program n) (cert : NeqCertificate n) : Bool :=
  let evalP := Semantics.eval P cert.witness
  let evalQ := Semantics.eval Q cert.witness
  decide (cert.valP = evalP) && decide (cert.valQ = evalQ) && decide (cert.valP ≠ cert.valQ)

/-! ## Section 4: Soundness Theorems (T16) -/

private theorem checkRecord_eq_true_iff {n : Nat} (P Q : Semantics.Program n) (r : EvalRecord n) :
    checkRecord P Q r = true ↔
      r.valP = Semantics.eval P r.point ∧
      r.valQ = Semantics.eval Q r.point ∧
      r.valP = r.valQ := by
  unfold checkRecord
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- **T16 (Soundness of Independent Equivalence Checker)**:
    If `checkEq P Q cert = true`, then `P` and `Q` are semantically equivalent over all of `Rat^n`. -/
theorem checkEq_sound {n : Nat} (P Q : Semantics.Program n) (cert : EqCertificate n)
    (h : checkEq P Q cert = true) :
    Semantics.ProgramEquivalent P Q := by
  unfold checkEq at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hd, hs⟩, _hprimes⟩, hcov⟩, hrecs⟩
  have hP : Algebra.IsBoundedSparse P cert.degBound cert.sparsityBound :=
    Algebra.IsBoundedSparse.mono (combinedBounds_sound_left P Q) hd hs
  have hQ : Algebra.IsBoundedSparse Q cert.degBound cert.sparsityBound :=
    Algebra.IsBoundedSparse.mono (combinedBounds_sound_right P Q) hd hs
  rw [HittingSet.differential_testing_complete P Q hP hQ]
  intro x hx
  rw [List.all_eq_true] at hcov hrecs
  have hx_any := hcov x hx
  rw [List.any_eq_true] at hx_any
  rcases hx_any with ⟨r, hr_mem, hr_eq⟩
  have hpt : r.point = x := (HittingSet.pointEqBool_eq_true_iff r.point x).mp hr_eq
  rcases (checkRecord_eq_true_iff P Q r).mp (hrecs r hr_mem) with ⟨hvalP, hvalQ, hvalEq⟩
  rw [← hpt, ← hvalP, ← hvalQ]
  exact hvalEq

/-- **T16 (Soundness of Independent Non-Equivalence Checker)**:
    If `checkNeq P Q cert = true`, then `P` and `Q` are NOT semantically equivalent. -/
theorem checkNeq_sound {n : Nat} (P Q : Semantics.Program n) (cert : NeqCertificate n)
    (h : checkNeq P Q cert = true) :
    ¬ Semantics.ProgramEquivalent P Q := by
  unfold checkNeq at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hvalP, hvalQ⟩, hne⟩
  intro heq
  apply hne
  rw [hvalP, hvalQ]
  exact heq cert.witness

/-! ## Section 5: Producer Validity & Completeness Theorems (T16) -/

private theorem buildEqRecords_some_props {n : Nat} (P Q : Semantics.Program n)
    (pts : List (Fin n → Rat)) (recs : List (EvalRecord n))
    (h : buildEqRecords P Q pts = some recs) :
    (∀ x ∈ pts, ∃ r ∈ recs, r.point = x) ∧
    (∀ r ∈ recs, checkRecord P Q r = true) := by
  induction pts generalizing recs with
  | nil =>
    simp only [buildEqRecords, Option.some.injEq] at h
    subst h
    exact ⟨(fun _ hx => nomatch hx), (fun _ hr => nomatch hr)⟩
  | cons y ys ih =>
    simp only [buildEqRecords] at h
    split at h
    · rename_i heq
      cases hrest : buildEqRecords P Q ys with
      | none =>
        rw [hrest] at h
        cases h
      | some rest =>
        rw [hrest] at h
        simp only [Option.some.injEq] at h
        subst h
        rcases ih rest hrest with ⟨hcov, hchk⟩
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨{ point := x, valP := Semantics.eval P x, valQ := Semantics.eval Q x },
              List.mem_cons_self .., rfl⟩
          · rcases hcov x hx' with ⟨r, hr_mem, hr_pt⟩
            exact ⟨r, List.mem_cons_of_mem _ hr_mem, hr_pt⟩
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact (checkRecord_eq_true_iff P Q _).mpr ⟨rfl, rfl, heq⟩
          · exact hchk r hr'
    · cases h

private theorem buildEqRecords_of_forall_eq {n : Nat} (P Q : Semantics.Program n)
    (pts : List (Fin n → Rat)) (hall : ∀ x ∈ pts, Semantics.eval P x = Semantics.eval Q x) :
    ∃ recs, buildEqRecords P Q pts = some recs := by
  induction pts with
  | nil =>
    exact ⟨[], rfl⟩
  | cons y ys ih =>
    have hy : Semantics.eval P y = Semantics.eval Q y := hall y (List.mem_cons_self ..)
    rcases ih (fun x hx => hall x (List.mem_cons_of_mem y hx)) with ⟨rest, hrest⟩
    refine ⟨{ point := y, valP := Semantics.eval P y, valQ := Semantics.eval Q y } :: rest, ?_⟩
    simp [buildEqRecords, hy, hrest]

/-- **T16 (Validity of Produced Equivalence Certificates)**:
    Every certificate returned by `produceEqCertificate P Q` passes the independent checker
    `checkEq P Q`. -/
theorem produceEqCertificate_valid {n : Nat} (P Q : Semantics.Program n) (cert : EqCertificate n)
    (h : produceEqCertificate P Q = some cert) :
    checkEq P Q cert = true := by
  unfold produceEqCertificate at h
  dsimp only at h
  cases hrecs : buildEqRecords P Q
      (generateHittingSet n (combinedBounds P Q).1 (combinedBounds P Q).2) with
  | none =>
    rw [hrecs] at h
    cases h
  | some recs =>
    rw [hrecs] at h
    simp only [Option.some.injEq] at h
    subst h
    rcases buildEqRecords_some_props P Q _ recs hrecs with ⟨hcov, hchk⟩
    unfold checkEq
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.any_eq_true]
    refine ⟨⟨⟨⟨Nat.le_refl _, Nat.le_refl _⟩, trivial⟩, ?_⟩, hchk⟩
    intro x hx
    have hx_gen : x ∈ generateHittingSet n (combinedBounds P Q).1 (combinedBounds P Q).2 :=
      mem_generateHittingSet_iff.mpr hx
    rcases hcov x hx_gen with ⟨r, hr_mem, hr_pt⟩
    exact ⟨r, hr_mem, (HittingSet.pointEqBool_eq_true_iff r.point x).mpr hr_pt⟩

/-- **T16 (Validity of Produced Non-Equivalence Certificates)**:
    Every certificate returned by `produceNeqCertificate P Q` passes the independent checker
    `checkNeq P Q`. -/
theorem produceNeqCertificate_valid {n : Nat} (P Q : Semantics.Program n) (cert : NeqCertificate n)
    (h : produceNeqCertificate P Q = some cert) :
    checkNeq P Q cert = true := by
  unfold produceNeqCertificate at h
  cases hv : verifyEquivalence P Q with
  | equivalent =>
    rw [hv] at h
    cases h
  | unknown msg =>
    rw [hv] at h
    cases h
  | notEquivalent x valP valQ =>
    rw [hv] at h
    simp only [Option.some.injEq] at h
    subst h
    unfold verifyEquivalence at hv
    rcases scanPoints_notEquivalent_sound (Semantics.eval P) (Semantics.eval Q) _ x valP valQ hv
      with ⟨_, hvalP, hvalQ, hne⟩
    unfold checkNeq
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hvalP, hvalQ⟩, hne⟩

/-- Whenever `P` and `Q` are semantically equivalent, `produceEqCertificate P Q` succeeds
    and returns a certificate accepted by `checkEq`. -/
theorem produceEqCertificate_of_equiv {n : Nat} (P Q : Semantics.Program n)
    (heq : Semantics.ProgramEquivalent P Q) :
    ∃ cert, produceEqCertificate P Q = some cert ∧ checkEq P Q cert = true := by
  rcases buildEqRecords_of_forall_eq P Q
      (generateHittingSet n (combinedBounds P Q).1 (combinedBounds P Q).2)
      (fun x _ => heq x) with ⟨recs, hrecs⟩
  let cert : EqCertificate n :=
    { degBound := (combinedBounds P Q).1
      sparsityBound := (combinedBounds P Q).2
      primes := Algebra.firstPrimes
        (Algebra.primeCount n (combinedBounds P Q).1 (2 * (combinedBounds P Q).2))
      records := recs }
  have hprod : produceEqCertificate P Q = some cert := by
    unfold produceEqCertificate
    dsimp only
    rw [hrecs]
  exact ⟨cert, hprod, produceEqCertificate_valid P Q cert hprod⟩

/-- Whenever `P` and `Q` are NOT semantically equivalent, `produceNeqCertificate P Q` succeeds
    and returns a counterexample certificate accepted by `checkNeq`. -/
theorem produceNeqCertificate_of_not_equiv {n : Nat} (P Q : Semantics.Program n)
    (hne : ¬ Semantics.ProgramEquivalent P Q) :
    ∃ cert, produceNeqCertificate P Q = some cert ∧ checkNeq P Q cert = true := by
  cases hv : verifyEquivalence P Q with
  | equivalent =>
    exfalso
    apply hne
    unfold verifyEquivalence at hv
    have hall := (scanPoints_eq_equivalent_iff (Semantics.eval P) (Semantics.eval Q) _).mp hv
    rw [HittingSet.differential_testing_complete P Q
      (combinedBounds_sound_left P Q) (combinedBounds_sound_right P Q)]
    intro x hx
    exact hall x (mem_generateHittingSet_iff.mpr hx)
  | unknown msg =>
    exfalso
    unfold verifyEquivalence at hv
    exact scanPoints_ne_unknown (Semantics.eval P) (Semantics.eval Q) _ msg hv
  | notEquivalent x valP valQ =>
    let cert : NeqCertificate n := { witness := x, valP := valP, valQ := valQ }
    have hprod : produceNeqCertificate P Q = some cert := by
      unfold produceNeqCertificate
      rw [hv]
    exact ⟨cert, hprod, produceNeqCertificate_valid P Q cert hprod⟩

end VerifiedDifferentialTesting.Verification
