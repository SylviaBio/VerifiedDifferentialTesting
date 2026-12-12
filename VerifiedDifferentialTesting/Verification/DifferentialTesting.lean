import VerifiedDifferentialTesting.HittingSet.Multivariate
import VerifiedDifferentialTesting.HittingSet.UpperBound
import VerifiedDifferentialTesting.HittingSet.EncodingComplexity
import VerifiedDifferentialTesting.Semantics.Evaluation
import VerifiedDifferentialTesting.Verification.StaticAnalysis

/-!
# Computable Hitting-Set Generator and End-to-End Verifiers (Roadmap Task T14)

Implements:
1. **T14 (`generateHittingSet`, `generateHittingSet_eq`)**:
   A fast, explicit, computable hitting-set generator that computes modular Kronecker
   weights iteratively via modular multiplication `w_{i+1} = (w_i * (d + 1)) % p` and
   constructs each coordinate directly as `((2 ^ (j * w) : Nat) : Rat)` without
   repeated rational exponentiation, together with the exact equality proof
   `generateHittingSet n d s = HittingSet.hittingSet n d s`.
2. **Deduplicated Generator (`generateHittingSetDedup`)**:
   Computable deduplication with membership equivalence (`mem_generateHittingSetDedup_iff`)
   and length bound (`generateHittingSetDedup_length_le`).
3. **Verification Results & Resource Budgets (`VerifyResult`, `ResourceBudget`)**:
   Explicit three-valued verification outcome (`equivalent`, `notEquivalent`, `unknown`)
   and explicit resource caps (`maxQueries`, `maxPrimes`, `maxCoordBits`).
4. **Unbounded Verifiers (`verifyEquivalence`, `verifyEquivalenceSLP`)**:
   Structurally recursive over the generated hitting set (hence kernel-guaranteed to
   terminate), operating on both AST programs (`Program n`) and shared DAGs (`RootedSLP n`)
   without unfolding shared subexpressions.
5. **Budgeted Verifier (`verifyEquivalenceBudgeted`)**:
   Checks the prime budget BEFORE enumerating primes, checks the coordinate bit-length
   bound, and enforces the query cap—returning `.unknown` rather than `.equivalent`
   whenever any resource budget is exhausted.

Zero external dependencies: pure Lean 4.36.0 (`Init` and `Std`).
-/

namespace VerifiedDifferentialTesting.Verification

open VerifiedDifferentialTesting.Semantics
open VerifiedDifferentialTesting.HittingSet

/-! ## Section 1: Fast Iterative Modular Weight Computation & Generator (T14) -/

private theorem mod_mul_mod_eq (a b p : Nat) :
    (a % p * b) % p = (a * b) % p := by
  rw [Nat.mul_mod (a % p) b p, Nat.mod_mod, ← Nat.mul_mod]

/-- Tail-recursive helper computing `[cur, (cur * (d + 1)) % p, ...]` of length `k`
    appended onto `acc`. -/
def computeWeightsAux (d p : Nat) :
    (k : Nat) → (cur : Nat) → (acc : Array Nat) →
      { arr : Array Nat // arr.size = acc.size + k }
  | 0, _, acc => ⟨acc, by simp⟩
  | k + 1, cur, acc =>
    let next := (cur * (d + 1)) % p
    let ⟨res, hsz⟩ := computeWeightsAux d p k next (acc.push cur)
    ⟨res, by simp [hsz]; omega⟩

private theorem computeWeightsAux_getElem_lt (d p : Nat) (k cur : Nat) (acc : Array Nat)
    (idx : Nat) (hidx : idx < acc.size) :
    (computeWeightsAux d p k cur acc).val[idx]'(by
      rw [(computeWeightsAux d p k cur acc).property]; omega) = acc[idx]'hidx := by
  induction k generalizing cur acc with
  | zero => rfl
  | succ k ih =>
    simp only [computeWeightsAux]
    have hlt : idx < (acc.push cur).size := by simp; omega
    rw [ih ((cur * (d + 1)) % p) (acc.push cur) hlt]
    exact Array.getElem_push_lt hidx

private theorem computeWeightsAux_getElem_ge (d p : Nat) (k cur : Nat) (acc : Array Nat)
    (hcur : cur % p = cur) (m : Nat) (hm : m < k) :
    (computeWeightsAux d p k cur acc).val[acc.size + m]'(by
      rw [(computeWeightsAux d p k cur acc).property]; omega) =
      (cur * (d + 1) ^ m) % p := by
  induction k generalizing cur acc m with
  | zero => omega
  | succ k ih =>
    simp only [computeWeightsAux]
    cases m with
    | zero =>
      have hlt : acc.size < (acc.push cur).size := by simp
      have hget := computeWeightsAux_getElem_lt d p k ((cur * (d + 1)) % p) (acc.push cur)
        acc.size hlt
      simp only [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
      rw [hget, Array.getElem_push_eq, hcur]
    | succ m' =>
      have hm' : m' < k := by omega
      have hnext : ((cur * (d + 1)) % p) % p = (cur * (d + 1)) % p := Nat.mod_mod _ _
      have hih := ih ((cur * (d + 1)) % p) (acc.push cur) hnext m' hm'
      have hidx : acc.size + (m' + 1) = (acc.push cur).size + m' := by simp; omega
      have hstep :
          (computeWeightsAux d p k ((cur * (d + 1)) % p) (acc.push cur)).val[acc.size + (m' + 1)]'(by
            rw [(computeWeightsAux d p k ((cur * (d + 1)) % p) (acc.push cur)).property]
            simp; omega) =
          (computeWeightsAux d p k ((cur * (d + 1)) % p) (acc.push cur)).val[(acc.push cur).size + m']'(by
            rw [(computeWeightsAux d p k ((cur * (d + 1)) % p) (acc.push cur)).property]
            omega) := by
        congr 1
      rw [hstep, hih, mod_mul_mod_eq, Nat.mul_assoc, ← Nat.pow_succ']

/-- Compute the array of modular Kronecker weights `[((d + 1)^i) % p | i ∈ 0..n-1]`
    in `O(n)` modular multiplications. -/
def computeWeights (n d p : Nat) : { arr : Array Nat // arr.size = n } :=
  let ⟨arr, hsz⟩ := computeWeightsAux d p n (1 % p) (Array.mkEmpty n)
  ⟨arr, by simpa using hsz⟩

/-- Every entry `i` of `computeWeights n d p` equals `Algebra.weight d p i`. -/
theorem computeWeights_getElem (n d p : Nat) (i : Fin n) :
    (computeWeights n d p).val[i.val]'(by
      rw [(computeWeights n d p).property]; exact i.isLt) = Algebra.weight d p i := by
  unfold computeWeights Algebra.weight
  have hcur : (1 % p) % p = 1 % p := Nat.mod_mod 1 p
  have hge := computeWeightsAux_getElem_ge d p n (1 % p) (Array.mkEmpty n) hcur i.val i.isLt
  have hzero : (Array.mkEmpty (α := Nat) n).size + i.val = i.val := by simp
  have hstep :
      (computeWeightsAux d p n (1 % p) (Array.mkEmpty n)).val[i.val]'(by
        rw [(computeWeightsAux d p n (1 % p) (Array.mkEmpty n)).property]; simp) =
      (computeWeightsAux d p n (1 % p) (Array.mkEmpty n)).val[(Array.mkEmpty n).size + i.val]'(by
        rw [(computeWeightsAux d p n (1 % p) (Array.mkEmpty n)).property]; omega) := by
    congr 1
    exact hzero.symm
  rw [hstep, hge, mod_mul_mod_eq, Nat.one_mul]

/-- Construct a single deterministic test point from precomputed modular weights
    using fast natural power-of-2 computation and a single cast to `Rat`. -/
def generatePointFromWeights {n : Nat} (ws : { arr : Array Nat // arr.size = n }) (j : Nat) :
    Fin n → Rat :=
  fun i =>
    let w := ws.val[i.val]'(by rw [ws.property]; exact i.isLt)
    ((2 ^ (j * w) : Nat) : Rat)

/-- `generatePointFromWeights (computeWeights n d p) j` coincides identically with
    `HittingSet.testPoint n d p j`. -/
theorem generatePointFromWeights_eq_testPoint (n d p j : Nat) :
    generatePointFromWeights (computeWeights n d p) j = HittingSet.testPoint n d p j := by
  funext i
  simp only [generatePointFromWeights, computeWeights_getElem]
  rw [HittingSet.testPoint_eq_natCast, HittingSet.coordVal, HittingSet.coordExp]

/-- **T14 (Per-Prime Computable Test-Point Block Generator)**:
    Computes weights once per prime `p` and generates all `2 * s` points for `p`. -/
def generateHittingSetForPrime (n d s p : Nat) : List (Fin n → Rat) :=
  let ws := computeWeights n d p
  (List.range (2 * s)).map (generatePointFromWeights ws)

/-- Exact equality between `generateHittingSetForPrime` and `HittingSet.hittingSetForPrime`. -/
theorem generateHittingSetForPrime_eq (n d s p : Nat) :
    generateHittingSetForPrime n d s p = HittingSet.hittingSetForPrime n d s p := by
  unfold generateHittingSetForPrime HittingSet.hittingSetForPrime
  apply List.map_congr_left
  intro j _
  exact generatePointFromWeights_eq_testPoint n d p j

/-- **T14 (Computable Universal Hitting-Set Generator)**:
    Explicit, executable generator for the universal deterministic hitting set `H_{n,d,s}`. -/
def generateHittingSet (n d s : Nat) : List (Fin n → Rat) :=
  (Algebra.firstPrimes (Algebra.primeCount n d (2 * s))).flatMap
    (generateHittingSetForPrime n d s)

/-- **T14 (Generator Correctness — Exact List Equality)**:
    The fast computable generator produces the exact same list of test points as the
    specification `HittingSet.hittingSet n d s`. -/
theorem generateHittingSet_eq (n d s : Nat) :
    generateHittingSet n d s = HittingSet.hittingSet n d s := by
  unfold generateHittingSet HittingSet.hittingSet
  have hfn : generateHittingSetForPrime n d s = HittingSet.hittingSetForPrime n d s := by
    funext p
    exact generateHittingSetForPrime_eq n d s p
  rw [hfn]

/-- **T14 (Generator Membership Equivalence)**:
    A point belongs to `generateHittingSet n d s` iff it belongs to `HittingSet.hittingSet n d s`. -/
theorem mem_generateHittingSet_iff {n d s : Nat} {x : Fin n → Rat} :
    x ∈ generateHittingSet n d s ↔ x ∈ HittingSet.hittingSet n d s := by
  rw [generateHittingSet_eq]

/-- Length of `generateHittingSet n d s` equals `(HittingSet.hittingSet n d s).length`. -/
theorem generateHittingSet_length (n d s : Nat) :
    (generateHittingSet n d s).length = (HittingSet.hittingSet n d s).length := by
  rw [generateHittingSet_eq]

/-- **T14 (Deduplicated Computable Generator)**:
    Computably deduplicates `generateHittingSet n d s`. -/
def generateHittingSetDedup (n d s : Nat) : List (Fin n → Rat) :=
  HittingSet.dedupPoints (generateHittingSet n d s)

/-- Exact equality between `generateHittingSetDedup` and `HittingSet.hittingSetDedup`. -/
theorem generateHittingSetDedup_eq (n d s : Nat) :
    generateHittingSetDedup n d s = HittingSet.hittingSetDedup n d s := by
  unfold generateHittingSetDedup HittingSet.hittingSetDedup
  rw [generateHittingSet_eq]

/-- Membership equivalence for the deduplicated computable generator. -/
theorem mem_generateHittingSetDedup_iff {n d s : Nat} {x : Fin n → Rat} :
    x ∈ generateHittingSetDedup n d s ↔ x ∈ HittingSet.hittingSet n d s := by
  rw [generateHittingSetDedup_eq]
  exact HittingSet.mem_hittingSetDedup_iff

/-- Cardinality bound for the deduplicated computable generator. -/
theorem generateHittingSetDedup_length_le (n d s : Nat) :
    (generateHittingSetDedup n d s).length ≤ (HittingSet.hittingSet n d s).length := by
  rw [generateHittingSetDedup_eq]
  exact HittingSet.hittingSetDedup_length_le n d s

/-! ## Section 2: Verification Outcomes & Resource Budgets -/

/-- Three-valued outcome of deterministic differential testing over `Rat^n`. -/
inductive VerifyResult (n : Nat) : Type where
  | equivalent : VerifyResult n
  | notEquivalent (x : Fin n → Rat) (valP valQ : Rat) : VerifyResult n
  | unknown (reason : String) : VerifyResult n

/-- Explicit resource limits enforced by the budgeted differential testing verifier. -/
structure ResourceBudget where
  maxQueries : Nat
  maxPrimes : Nat
  maxCoordBits : Nat
  deriving DecidableEq, Repr

/-! ## Section 3: Structurally Recursive Point Scanners & Unbounded Verifiers -/

/-- Structurally recursive scanner comparing two evaluators `evalA` and `evalB` across
    a finite list of test points. Terminates unconditionally by structural recursion. -/
def scanPoints {n : Nat} (evalA evalB : (Fin n → Rat) → Rat) :
    List (Fin n → Rat) → VerifyResult n
  | [] => .equivalent
  | x :: xs =>
    let valA := evalA x
    let valB := evalB x
    if valA = valB then
      scanPoints evalA evalB xs
    else
      .notEquivalent x valA valB

/-- `scanPoints` returns `.equivalent` iff `evalA` and `evalB` agree on every point in `pts`. -/
theorem scanPoints_eq_equivalent_iff {n : Nat} (evalA evalB : (Fin n → Rat) → Rat)
    (pts : List (Fin n → Rat)) :
    scanPoints evalA evalB pts = .equivalent ↔ ∀ x ∈ pts, evalA x = evalB x := by
  induction pts with
  | nil =>
    simp [scanPoints]
  | cons x xs ih =>
    simp only [scanPoints]
    by_cases h : evalA x = evalB x
    · simp only [h, ↓reduceIte, ih]
      constructor
      · intro hall y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact h
        · exact hall y hy'
      · intro hall y hy
        exact hall y (List.mem_cons_of_mem x hy)
    · simp only [h, ↓reduceIte, reduceCtorEq, false_iff]
      intro hall
      exact h (hall x (List.mem_cons_self ..))

/-- If `scanPoints` returns `.notEquivalent x a b`, then `x ∈ pts`, `a = evalA x`,
    `b = evalB x`, and `a ≠ b`. -/
theorem scanPoints_notEquivalent_sound {n : Nat} (evalA evalB : (Fin n → Rat) → Rat)
    (pts : List (Fin n → Rat)) (x : Fin n → Rat) (a b : Rat)
    (h : scanPoints evalA evalB pts = .notEquivalent x a b) :
    x ∈ pts ∧ a = evalA x ∧ b = evalB x ∧ a ≠ b := by
  induction pts with
  | nil =>
    simp [scanPoints] at h
  | cons y ys ih =>
    simp only [scanPoints] at h
    by_cases heq : evalA y = evalB y
    · simp only [heq, ↓reduceIte] at h
      rcases ih h with ⟨hmem, ha, hb, hne⟩
      exact ⟨List.mem_cons_of_mem y hmem, ha, hb, hne⟩
    · simp only [heq, ↓reduceIte, VerifyResult.notEquivalent.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨List.mem_cons_self .., rfl, rfl, heq⟩

/-- `scanPoints` never returns `.unknown`. -/
theorem scanPoints_ne_unknown {n : Nat} (evalA evalB : (Fin n → Rat) → Rat)
    (pts : List (Fin n → Rat)) (msg : String) :
    scanPoints evalA evalB pts ≠ .unknown msg := by
  induction pts with
  | nil => simp [scanPoints]
  | cons y ys ih =>
    simp only [scanPoints]
    split
    · exact ih
    · simp

/-- **Unbounded Differential Testing Verifier for Arithmetic Programs (`Program n`)**:
    Infers sound combined degree/sparsity bounds `(d, s) := combinedBounds P Q`,
    generates `generateHittingSet n d s`, and scans all test points. -/
def verifyEquivalence {n : Nat} (P Q : Semantics.Program n) : VerifyResult n :=
  let (d, s) := combinedBounds P Q
  scanPoints (Semantics.eval P) (Semantics.eval Q) (generateHittingSet n d s)

/-- **Unbounded Differential Testing Verifier for Rooted SLPs (`RootedSLP n`)**:
    Uses `combinedBoundsSLP` and `evalRootedSLP` directly on shared DAGs without unfolding. -/
def verifyEquivalenceSLP {n : Nat} (S₁ S₂ : Semantics.RootedSLP n) : VerifyResult n :=
  let (d, s) := combinedBoundsSLP S₁ S₂
  scanPoints (Semantics.evalRootedSLP S₁) (Semantics.evalRootedSLP S₂) (generateHittingSet n d s)

/-! ## Section 4: Budgeted Scanner & Budgeted Verifier -/

/-- Structurally recursive budgeted scanner with remaining query counter `rem`.
    NEVER returns `.equivalent` if points remain when `rem` reaches `0`. -/
def scanPointsBudgeted {n : Nat} (evalA evalB : (Fin n → Rat) → Rat) :
    Nat → List (Fin n → Rat) → VerifyResult n
  | _, [] => .equivalent
  | 0, _ :: _ => .unknown "query budget exceeded"
  | rem + 1, x :: xs =>
    let valA := evalA x
    let valB := evalB x
    if valA = valB then
      scanPointsBudgeted evalA evalB rem xs
    else
      .notEquivalent x valA valB

/-- If `scanPointsBudgeted` returns `.equivalent`, then `evalA` and `evalB` agree on
    every point in `pts` (all points were exhaustively checked). -/
theorem scanPointsBudgeted_equivalent_sound {n : Nat} (evalA evalB : (Fin n → Rat) → Rat)
    (rem : Nat) (pts : List (Fin n → Rat))
    (h : scanPointsBudgeted evalA evalB rem pts = .equivalent) :
    ∀ x ∈ pts, evalA x = evalB x := by
  induction pts generalizing rem with
  | nil =>
    intro _ hx
    cases hx
  | cons y ys ih =>
    cases rem with
    | zero =>
      simp [scanPointsBudgeted] at h
    | succ rem' =>
      simp only [scanPointsBudgeted] at h
      by_cases heq : evalA y = evalB y
      · simp only [heq, ↓reduceIte] at h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact heq
        · exact ih rem' h x hx'
      · simp only [heq, ↓reduceIte, reduceCtorEq] at h

/-- If `scanPointsBudgeted` returns `.notEquivalent x a b`, then `x ∈ pts`, `a = evalA x`,
    `b = evalB x`, and `a ≠ b`. -/
theorem scanPointsBudgeted_notEquivalent_sound {n : Nat} (evalA evalB : (Fin n → Rat) → Rat)
    (rem : Nat) (pts : List (Fin n → Rat)) (x : Fin n → Rat) (a b : Rat)
    (h : scanPointsBudgeted evalA evalB rem pts = .notEquivalent x a b) :
    x ∈ pts ∧ a = evalA x ∧ b = evalB x ∧ a ≠ b := by
  induction pts generalizing rem with
  | nil =>
    simp [scanPointsBudgeted] at h
  | cons y ys ih =>
    cases rem with
    | zero =>
      simp [scanPointsBudgeted] at h
    | succ rem' =>
      simp only [scanPointsBudgeted] at h
      by_cases heq : evalA y = evalB y
      · simp only [heq, ↓reduceIte] at h
        rcases ih rem' h with ⟨hmem, ha, hb, hne⟩
        exact ⟨List.mem_cons_of_mem y hmem, ha, hb, hne⟩
      · simp only [heq, ↓reduceIte, VerifyResult.notEquivalent.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨List.mem_cons_self .., rfl, rfl, heq⟩

/-- **Budgeted Differential Testing Verifier**:
    1. Checks `Algebra.primeCount n d (2 * s) ≤ budget.maxPrimes` BEFORE generating primes.
    2. Checks the worst-case coordinate bit-length `1 + (2 * s - 1) * (HittingSet.pMax n d s - 1) ≤ budget.maxCoordBits`.
    3. Scans `generateHittingSet n d s` with remaining query budget `budget.maxQueries`.
    Returns `.unknown` whenever any resource limit is exceeded; NEVER claims `.equivalent`
    after an incomplete scan. -/
def verifyEquivalenceBudgeted {n : Nat} (budget : ResourceBudget)
    (P Q : Semantics.Program n) : VerifyResult n :=
  let (d, s) := combinedBounds P Q
  if Algebra.primeCount n d (2 * s) > budget.maxPrimes then
    .unknown "prime budget exceeded"
  else if 1 + (2 * s - 1) * (HittingSet.pMax n d s - 1) > budget.maxCoordBits then
    .unknown "coordinate bit-length budget exceeded"
  else
    scanPointsBudgeted (Semantics.eval P) (Semantics.eval Q) budget.maxQueries
      (generateHittingSet n d s)

/-- `generateHittingSet n d s` is always nonempty whenever `1 ≤ s`. -/
theorem generateHittingSet_ne_nil {n d s : Nat} (hs : 1 ≤ s) :
    generateHittingSet n d s ≠ [] := by
  intro hnil
  have hlen : (generateHittingSet n d s).length = 0 := by simp [hnil]
  rw [generateHittingSet_length, HittingSet.hittingSet_length] at hlen
  have hK : 1 ≤ Algebra.primeCount n d (2 * s) := by
    unfold Algebra.primeCount
    omega
  have hpos : 0 < 2 * s * Algebra.primeCount n d (2 * s) :=
    Nat.mul_pos (by omega) (by omega)
  omega

/-- Whenever `budget.maxQueries = 0`, `verifyEquivalenceBudgeted` ALWAYS returns `.unknown`
    (never `.equivalent` and never `.notEquivalent`) for any pair of programs `P, Q`. -/
theorem verifyEquivalenceBudgeted_zero_queries_unknown {n : Nat}
    (budget : ResourceBudget) (hzero : budget.maxQueries = 0)
    (P Q : Semantics.Program n) :
    ∃ reason, verifyEquivalenceBudgeted budget P Q = .unknown reason := by
  unfold verifyEquivalenceBudgeted
  dsimp only
  split
  · exact ⟨"prime budget exceeded", rfl⟩
  · split
    · exact ⟨"coordinate bit-length budget exceeded", rfl⟩
    · rw [hzero]
      have hne := generateHittingSet_ne_nil (n := n) (d := (combinedBounds P Q).1)
        (combinedBounds_sparsity_pos P Q)
      cases hpts : generateHittingSet n (combinedBounds P Q).1 (combinedBounds P Q).2 with
      | nil => exact absurd hpts hne
      | cons x xs =>
        exact ⟨"query budget exceeded", rfl⟩

end VerifiedDifferentialTesting.Verification
