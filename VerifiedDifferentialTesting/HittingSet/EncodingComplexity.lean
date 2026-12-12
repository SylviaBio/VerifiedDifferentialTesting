import VerifiedDifferentialTesting.HittingSet.Multivariate
import VerifiedDifferentialTesting.HittingSet.UpperBound

/-!
# Input Encoding Bit-Length Bounds and Abstract Verification Cost Model (Roadmap Task T11B / P3.2)

Formalizes the bit-length complexity of the universal hitting set `hittingSet n d s` and the
abstract verification cost decomposition required by Roadmap Section 6 / P3.2:

1. **Exact Natural Power-of-2 Coordinate Representation**:
   - `coordExp d p j i = j * Algebra.weight d p i`
   - `coordVal d p j i = 2 ^ coordExp d p j i`
   - `testPoint_eq_natCast`: `testPoint n d p j i = ((coordVal d p j i : Nat) : Rat)`
2. **Exact Binary Bit-Length**:
   - `natBitLength m = Algebra.bitWidth m` (exact binary digit count `⌊log₂ m⌋ + 1` for `m ≥ 1`)
   - `natBitLength_two_pow`: `natBitLength (2 ^ e) = e + 1`
3. **Maximum Prime Bound (`pMax`)**:
   - `pMax n d s = (Algebra.firstPrimes (Algebra.primeCount n d (2 * s))).foldl max 0`
   - `le_pMax`: every prime in `firstPrimes (primeCount n d (2 * s))` is `≤ pMax n d s`
   - `pMax_le_poly`: `pMax n d s ≤ 8 * K * (Algebra.bitWidth K + 1)` where
     `K = Algebra.primeCount n d (2 * s)`
4. **Coordinate & Total Encoding Bit-Length Upper Bounds (P3.2)**:
   - `coordExp_le`: `coordExp d p j i ≤ (2 * s - 1) * (p - 1)`
   - `coordBitLength_le`: `natBitLength (coordVal d p j i) ≤ 1 + (2 * s - 1) * (pMax n d s - 1)`
   - `totalEncodingBits_le`:
     `totalEncodingBits n d s ≤ (hittingSet n d s).length * n * (1 + (2 * s - 1) * (pMax n d s - 1))`
   - Closed-form polynomial bounds in `(n, s, Algebra.bitWidth d)`:
     `totalEncodingBits_le_closed_form` and `totalEncodingBits_le_poly`.
5. **Abstract Verification Cost Decomposition (`CostModel`, `totalVerifyCost_le`)**:
   Models total differential testing cost as
   `tAnalysis + tGen + ∑_{x ∈ H} (tEvalP x + tEvalQ x + tCompare x)`.

   **Important Complexity Boundary (Roadmap P3.2 Acceptance Criterion)**:
   While the hitting-set cardinality `|H_{n,d,s}|`, the maximum prime `pMax n d s`, and the
   total input encoding bit-length `totalEncodingBits n d s` are all proved to be polynomial in
   `(n, s, Algebra.bitWidth d)`, the exact rational evaluation bit-cost `tEvalP x` (and `tEvalQ x`)
   of an arbitrary arithmetic program / SLP can still grow **exponentially** in program size under
   repeated squaring (e.g., computing `x ^ (2 ^ k)` in `k` multiplications produces values of
   bit-length `Ω(2 ^ k)` even on small inputs). Accordingly, `totalVerifyCost_le` isolates the
   per-point evaluation bounds `B_P, B_Q` cleanly rather than over-claiming unconditional
   polynomial exact-evaluation bit-time for unrestricted repeated-squaring DAGs.

Zero external dependencies: pure Lean 4.36.0.
-/

namespace VerifiedDifferentialTesting.HittingSet

/-! ## Section 1: Natural Power-of-2 Coordinate Representation -/

/-- Exact exponent `j * ((d + 1)^i mod p)` of coordinate `i` of `testPoint n d p j`. -/
def coordExp {n : Nat} (d p j : Nat) (i : Fin n) : Nat :=
  j * Algebra.weight d p i

/-- Exact natural-number value `2 ^ (j * ((d + 1)^i mod p))` of coordinate `i` of `testPoint n d p j`. -/
def coordVal {n : Nat} (d p j : Nat) (i : Fin n) : Nat :=
  2 ^ coordExp d p j i

private theorem natCast_rat_two_pow (e : Nat) :
    ((2 ^ e : Nat) : Rat) = (2 : Rat) ^ e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [Nat.pow_succ, Rat.pow_succ, Rat.natCast_mul, ih]
    rfl

/-- Every coordinate of `testPoint n d p j` is the exact rational cast of the positive
    natural power of 2 `coordVal d p j i`. -/
theorem testPoint_eq_natCast {n : Nat} (d p j : Nat) (i : Fin n) :
    testPoint n d p j i = ((coordVal d p j i : Nat) : Rat) := by
  rw [testPoint_eq_two_pow_mul, coordVal, coordExp, natCast_rat_two_pow]

/-! ## Section 2: Binary Bit-Length of Natural Numbers -/

/-- Binary bit-length of a natural number `m` (`0` for `m = 0`, and `⌊log₂ m⌋ + 1` for `m ≥ 1`). -/
def natBitLength (m : Nat) : Nat :=
  Algebra.bitWidth m

@[simp]
theorem natBitLength_zero : natBitLength 0 = 0 :=
  Algebra.bitWidth_zero

/-- Exact binary bit-length of every power of two: `natBitLength (2 ^ e) = e + 1`. -/
theorem natBitLength_two_pow (e : Nat) : natBitLength (2 ^ e) = e + 1 := by
  induction e with
  | zero =>
    unfold natBitLength
    rw [Nat.pow_zero, Algebra.bitWidth_succ]
    simp
  | succ e ih =>
    unfold natBitLength at ih ⊢
    have hpos : 1 ≤ 2 ^ (e + 1) := Nat.pow_pos (by decide : 0 < 2)
    have hpred : 2 ^ (e + 1) = (2 ^ (e + 1) - 1) + 1 := (Nat.sub_add_cancel hpos).symm
    have hdiv : 2 ^ (e + 1) / 2 = 2 ^ e := by
      rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    conv => lhs; rw [hpred]
    rw [Algebra.bitWidth_succ, ← hpred, hdiv, ih]
    omega

/-- Strict upper bound: `m < 2 ^ natBitLength m`. -/
theorem lt_two_pow_natBitLength (m : Nat) : m < 2 ^ natBitLength m :=
  Algebra.succ_le_two_pow_bitWidth m

/-- Exactness lower bound for positive naturals: `2 ^ (natBitLength m - 1) ≤ m`. -/
theorem two_pow_natBitLength_sub_one_le (m : Nat) (hm : 1 ≤ m) :
    2 ^ (natBitLength m - 1) ≤ m :=
  Nat.le_of_lt_succ (Algebra.two_pow_bitWidth_sub_one_lt m hm)

/-! ## Section 3: Maximum Prime `pMax` and Polynomial Upper Bound -/

private theorem le_foldl_max_init (l : List Nat) (a : Nat) :
    a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact Nat.le_refl a
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left a x) (ih (max a x))

private theorem mem_le_foldl_max {l : List Nat} {x : Nat} (a : Nat) (hx : x ∈ l) :
    x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases hx
  | cons y rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Nat.le_trans (Nat.le_max_right a x) (le_foldl_max_init rest (max a x))
    · exact ih (max a y) hx'

private theorem foldl_max_le (l : List Nat) (a B : Nat) (ha : a ≤ B)
    (hl : ∀ x ∈ l, x ≤ B) : l.foldl max a ≤ B := by
  induction l generalizing a with
  | nil => exact ha
  | cons y rest ih =>
    simp only [List.foldl_cons]
    apply ih (max a y) (Nat.max_le.mpr ⟨ha, hl y (List.mem_cons_self ..)⟩)
    intro x hx
    exact hl x (List.mem_cons_of_mem y hx)

/-- Largest prime in the universal prime list `Algebra.firstPrimes (Algebra.primeCount n d (2 * s))`. -/
def pMax (n d s : Nat) : Nat :=
  (Algebra.firstPrimes (Algebra.primeCount n d (2 * s))).foldl max 0

/-- Every prime in `Algebra.firstPrimes (Algebra.primeCount n d (2 * s))` is at most `pMax n d s`. -/
theorem le_pMax {n d s p : Nat}
    (hp : p ∈ Algebra.firstPrimes (Algebra.primeCount n d (2 * s))) :
    p ≤ pMax n d s :=
  mem_le_foldl_max 0 hp

/-- `pMax n d s ≥ 2` for all `n, d, s` (since `primeCount n d (2 * s) ≥ 1`, so `firstPrimes` is nonempty). -/
theorem two_le_pMax (n d s : Nat) : 2 ≤ pMax n d s := by
  have hlen : (Algebra.firstPrimes (Algebra.primeCount n d (2 * s))).length =
      Algebra.primeCount n d (2 * s) := Algebra.firstPrimes_length _
  cases hps : Algebra.firstPrimes (Algebra.primeCount n d (2 * s)) with
  | nil =>
    rw [hps] at hlen
    simp [Algebra.primeCount] at hlen
  | cons p rest =>
    have hp_mem : p ∈ Algebra.firstPrimes (Algebra.primeCount n d (2 * s)) := by
      rw [hps]; exact List.mem_cons_self ..
    have hp2 : 2 ≤ p := (Algebra.firstPrimes_all_prime _ p hp_mem).two_le
    exact Nat.le_trans hp2 (le_pMax hp_mem)

/-- **T11B (Polynomial Upper Bound on `pMax`)**:
    `pMax n d s ≤ 8 * K * (Algebra.bitWidth K + 1)` where `K = Algebra.primeCount n d (2 * s)`. -/
theorem pMax_le_poly (n d s : Nat) :
    pMax n d s ≤
      8 * Algebra.primeCount n d (2 * s) * (Algebra.bitWidth (Algebra.primeCount n d (2 * s)) + 1) :=
  foldl_max_le _ 0 _ (Nat.zero_le _) (Algebra.firstPrimes_le_bound (Algebra.primeCount n d (2 * s)))

/-! ## Section 4: Exact Coordinate and Total Hitting-Set Bit-Length Bounds (P3.2) -/

/-- Modular Kronecker weights satisfy `Algebra.weight d p i ≤ p - 1` for every `p ≥ 1`. -/
theorem weight_le_pred {n : Nat} (d p : Nat) (hp : 1 ≤ p) (i : Fin n) :
    Algebra.weight d p i ≤ p - 1 := by
  unfold Algebra.weight
  have hlt : (d + 1) ^ i.val % p < p := Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) hp)
  omega

/-- **T11B (Coordinate Exponent Upper Bound)**:
    For every prime `p ∈ firstPrimes (primeCount n d (2 * s))`, `j < 2 * s`, and `i : Fin n`,
    `coordExp d p j i ≤ (2 * s - 1) * (p - 1)`. -/
theorem coordExp_le {n d s p j : Nat}
    (hp : p ∈ Algebra.firstPrimes (Algebra.primeCount n d (2 * s)))
    (hj : j < 2 * s) (i : Fin n) :
    coordExp d p j i ≤ (2 * s - 1) * (p - 1) := by
  unfold coordExp
  have hj_le : j ≤ 2 * s - 1 := by omega
  have hp1 : 1 ≤ p := Nat.le_trans (by decide : 1 ≤ 2) (Algebra.firstPrimes_all_prime _ p hp).two_le
  exact Nat.mul_le_mul hj_le (weight_le_pred d p hp1 i)

/-- **T11B (Exact Coordinate Bit-Length Upper Bound, Roadmap P3.2)**:
    Every coordinate of every test point in `hittingSet n d s` has binary bit-length at most
    `1 + (2 * s - 1) * (pMax n d s - 1)`. -/
theorem coordBitLength_le {n d s p j : Nat}
    (hp : p ∈ Algebra.firstPrimes (Algebra.primeCount n d (2 * s)))
    (hj : j < 2 * s) (i : Fin n) :
    natBitLength (coordVal d p j i) ≤ 1 + (2 * s - 1) * (pMax n d s - 1) := by
  unfold coordVal
  rw [natBitLength_two_pow]
  have hexp : coordExp d p j i ≤ (2 * s - 1) * (p - 1) := coordExp_le hp hj i
  have hpmax : p - 1 ≤ pMax n d s - 1 := Nat.sub_le_sub_right (le_pMax hp) 1
  have hmul : (2 * s - 1) * (p - 1) ≤ (2 * s - 1) * (pMax n d s - 1) :=
    Nat.mul_le_mul_left (2 * s - 1) hpmax
  omega

/-- Total binary bit-length of the `n` coordinates of a single test point `testPoint n d p j`. -/
def pointBitLength {n : Nat} (d p j : Nat) : Nat :=
  Algebra.natFinSum n (fun i => natBitLength (coordVal d p j i))

/-- Total binary bit-length of the `2 * s` test points in the block for prime `p`. -/
def primeBlockBitLength (n d s p : Nat) : Nat :=
  ((List.range (2 * s)).map (fun j => pointBitLength (n := n) d p j)).sum

/-- Total binary encoding bit-length of the entire universal hitting set `hittingSet n d s`. -/
def totalEncodingBits (n d s : Nat) : Nat :=
  ((Algebra.firstPrimes (Algebra.primeCount n d (2 * s))).map (primeBlockBitLength n d s)).sum

private theorem natFinSum_le_mul_bound (n B : Nat) (f : Fin n → Nat) (hf : ∀ i, f i ≤ B) :
    Algebra.natFinSum n f ≤ n * B := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Algebra.natFinSum_succ, Nat.succ_mul]
    have h0 := hf ⟨0, Nat.zero_lt_succ n⟩
    have htail := ih (fun i => f i.succ) (fun i => hf i.succ)
    omega

private theorem list_sum_map_le_mul {α : Type} (l : List α) (f : α → Nat) (B : Nat)
    (hf : ∀ x ∈ l, f x ≤ B) :
    (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha := hf a (List.mem_cons_self ..)
    have hrest := ih (fun x hx => hf x (List.mem_cons_of_mem a hx))
    omega

/-- Per-point encoding bit-length bound: at most `n * (1 + (2 * s - 1) * (pMax n d s - 1))`. -/
theorem pointBitLength_le {n d s p j : Nat}
    (hp : p ∈ Algebra.firstPrimes (Algebra.primeCount n d (2 * s)))
    (hj : j < 2 * s) :
    pointBitLength (n := n) d p j ≤ n * (1 + (2 * s - 1) * (pMax n d s - 1)) :=
  natFinSum_le_mul_bound n (1 + (2 * s - 1) * (pMax n d s - 1)) _
    (fun i => coordBitLength_le hp hj i)

/-- Per-prime block encoding bit-length bound. -/
theorem primeBlockBitLength_le {n d s p : Nat}
    (hp : p ∈ Algebra.firstPrimes (Algebra.primeCount n d (2 * s))) :
    primeBlockBitLength n d s p ≤ 2 * s * (n * (1 + (2 * s - 1) * (pMax n d s - 1))) := by
  unfold primeBlockBitLength
  have h := list_sum_map_le_mul (List.range (2 * s)) (fun j => pointBitLength (n := n) d p j)
    (n * (1 + (2 * s - 1) * (pMax n d s - 1)))
    (fun j hj => pointBitLength_le hp (List.mem_range.mp hj))
  simpa [List.length_range] using h

/-- **T11B (Total Hitting-Set Encoding Bit-Length Bound)**:
    `totalEncodingBits n d s ≤ (hittingSet n d s).length * n * (1 + (2 * s - 1) * (pMax n d s - 1))`. -/
theorem totalEncodingBits_le (n d s : Nat) :
    totalEncodingBits n d s ≤
      (hittingSet n d s).length * n * (1 + (2 * s - 1) * (pMax n d s - 1)) := by
  unfold totalEncodingBits
  let B := 1 + (2 * s - 1) * (pMax n d s - 1)
  have h := list_sum_map_le_mul (Algebra.firstPrimes (Algebra.primeCount n d (2 * s)))
    (primeBlockBitLength n d s) (2 * s * (n * B))
    (fun p hp => primeBlockBitLength_le hp)
  rw [Algebra.firstPrimes_length] at h
  have hrew : Algebra.primeCount n d (2 * s) * (2 * s * (n * B)) =
      (hittingSet n d s).length * n * B := by
    rw [hittingSet_length, Nat.mul_comm (Algebra.primeCount n d (2 * s)) (2 * s * (n * B)),
      Nat.mul_assoc (2 * s) (n * B), Nat.mul_comm (n * B) (Algebra.primeCount n d (2 * s)),
      ← Nat.mul_assoc (2 * s) (Algebra.primeCount n d (2 * s)),
      ← Nat.mul_assoc (2 * s * Algebra.primeCount n d (2 * s)) n B]
  exact hrew ▸ h

/-- Explicit closed-form upper bound on `pMax n d s` in terms of `(n, s, Algebra.bitWidth d)`
    preserving the logarithmic factor `Algebra.bitWidth K_bound + 1`. -/
theorem pMax_le_closed_form (n d s : Nat) :
    pMax n d s ≤
      8 * (2 * s ^ 2 * n * Algebra.bitWidth d + 1) *
        (Algebra.bitWidth (2 * s ^ 2 * n * Algebra.bitWidth d + 1) + 1) := by
  have hK := primeCount_two_mul_le n d s
  have hbw := Algebra.bitWidth_mono hK
  exact Nat.le_trans (pMax_le_poly n d s)
    (Nat.mul_le_mul (Nat.mul_le_mul_left 8 hK) (Nat.add_le_add_right hbw 1))

/-- Explicit closed-form bound on `1 + (2 * s - 1) * (pMax n d s - 1)` in terms of
    `(n, s, Algebra.bitWidth d)` (retaining the tight logarithmic factor). -/
theorem maxCoordBitLength_le_closed_form (n d s : Nat) :
    1 + (2 * s - 1) * (pMax n d s - 1) ≤
      1 + 16 * s * (2 * s ^ 2 * n * Algebra.bitWidth d + 1) *
        (Algebra.bitWidth (2 * s ^ 2 * n * Algebra.bitWidth d + 1) + 1) := by
  have hp := pMax_le_closed_form n d s
  have h1 : (2 * s - 1) * (pMax n d s - 1) ≤ (2 * s) * pMax n d s :=
    Nat.mul_le_mul (Nat.sub_le (2 * s) 1) (Nat.sub_le (pMax n d s) 1)
  have h2 : (2 * s) * pMax n d s ≤
      (2 * s) * (8 * (2 * s ^ 2 * n * Algebra.bitWidth d + 1) *
        (Algebra.bitWidth (2 * s ^ 2 * n * Algebra.bitWidth d + 1) + 1)) :=
    Nat.mul_le_mul_left (2 * s) hp
  have hrew : (2 * s) * (8 * (2 * s ^ 2 * n * Algebra.bitWidth d + 1) *
        (Algebra.bitWidth (2 * s ^ 2 * n * Algebra.bitWidth d + 1) + 1)) =
      16 * s * (2 * s ^ 2 * n * Algebra.bitWidth d + 1) *
        (Algebra.bitWidth (2 * s ^ 2 * n * Algebra.bitWidth d + 1) + 1) := by
    let K := 2 * s ^ 2 * n * Algebra.bitWidth d + 1
    let L := Algebra.bitWidth K + 1
    change (2 * s) * (8 * K * L) = 16 * s * K * L
    calc
      (2 * s) * (8 * K * L) = ((2 * s) * 8) * K * L := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      _ = (16 * s) * K * L := by
        congr 2
        calc
          (2 * s) * 8 = 8 * (2 * s) := Nat.mul_comm _ _
          _ = (8 * 2) * s := (Nat.mul_assoc 8 2 s).symm
          _ = 16 * s := rfl
  omega

/-- **T11B (Closed-Form Quasi-Linear-Log Total Bit-Length Bound in `(n, s, bitWidth d)`)**:
    Combines `totalEncodingBits_le`, `hittingSet_length_le_poly`, and `pMax_le_closed_form`. -/
theorem totalEncodingBits_le_closed_form (n d s : Nat) :
    totalEncodingBits n d s ≤
      (4 * s ^ 3 * n * Algebra.bitWidth d + 2 * s) * n *
        (1 + 16 * s * (2 * s ^ 2 * n * Algebra.bitWidth d + 1) *
          (Algebra.bitWidth (2 * s ^ 2 * n * Algebra.bitWidth d + 1) + 1)) := by
  exact Nat.le_trans (totalEncodingBits_le n d s)
    (Nat.mul_le_mul
      (Nat.mul_le_mul_right n (hittingSet_length_le_poly n d s))
      (maxCoordBitLength_le_closed_form n d s))

/-- **T11B (Pure Polynomial Total Bit-Length Bound in `(n, s, bitWidth d)`)**:
    Eliminates the nested `bitWidth` via `Algebra.bitWidth m ≤ m`, yielding a pure polynomial
    bound in `(n, s, Algebra.bitWidth d)`. -/
theorem totalEncodingBits_le_poly (n d s : Nat) :
    totalEncodingBits n d s ≤
      (4 * s ^ 3 * n * Algebra.bitWidth d + 2 * s) * n *
        (1 + 16 * s * (2 * s ^ 2 * n * Algebra.bitWidth d + 1) *
          (2 * s ^ 2 * n * Algebra.bitWidth d + 2)) := by
  have hbw : Algebra.bitWidth (2 * s ^ 2 * n * Algebra.bitWidth d + 1) + 1 ≤
      2 * s ^ 2 * n * Algebra.bitWidth d + 2 := by
    have := Algebra.bitWidth_le (2 * s ^ 2 * n * Algebra.bitWidth d + 1)
    omega
  exact Nat.le_trans (totalEncodingBits_le_closed_form n d s)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hbw) 1))

/-! ## Section 5: Abstract Verification Cost Decomposition (Roadmap P3.2) -/

/-- Abstract cost model for deterministic differential testing of two `n`-variate programs
    `P` and `Q` over a hitting set `H`:
    - `tAnalysis`: one-time static degree/sparsity analysis cost;
    - `tGen`: one-time hitting-set generation cost;
    - `tEvalP x`, `tEvalQ x`: cost of evaluating `P` and `Q` at test point `x`;
    - `tCompare x`: cost of comparing the two outputs at `x`. -/
structure CostModel (n : Nat) where
  tAnalysis : Nat
  tGen : Nat
  tEvalP : (Fin n → Rat) → Nat
  tEvalQ : (Fin n → Rat) → Nat
  tCompare : (Fin n → Rat) → Nat

/-- Per-point verification cost `tEvalP x + tEvalQ x + tCompare x`. -/
def pointVerifyCost {n : Nat} (M : CostModel n) (x : Fin n → Rat) : Nat :=
  M.tEvalP x + M.tEvalQ x + M.tCompare x

/-- Total verification cost across a hitting set `H`:
    `tAnalysis + tGen + ∑_{x ∈ H} (tEvalP x + tEvalQ x + tCompare x)`. -/
def totalVerifyCost {n : Nat} (M : CostModel n) (H : List (Fin n → Rat)) : Nat :=
  M.tAnalysis + M.tGen + (H.map (pointVerifyCost M)).sum

private theorem nat_sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

/-- Exact additive decomposition of `totalVerifyCost` into analysis, generation, evaluation of `P`,
    evaluation of `Q`, and comparison totals. -/
theorem totalVerifyCost_eq {n : Nat} (M : CostModel n) (H : List (Fin n → Rat)) :
    totalVerifyCost M H =
      M.tAnalysis + M.tGen +
        (H.map M.tEvalP).sum + (H.map M.tEvalQ).sum + (H.map M.tCompare).sum := by
  unfold totalVerifyCost pointVerifyCost
  rw [nat_sum_map_add H (fun x => M.tEvalP x + M.tEvalQ x) M.tCompare,
    nat_sum_map_add H M.tEvalP M.tEvalQ]
  omega

/-- **T11B / P3.2 (Abstract Verification Cost Decomposition Inequality)**:
    If per-point evaluation and comparison costs on `H` are bounded by `B_P, B_Q, B_C`, then
    `totalVerifyCost M H ≤ M.tAnalysis + M.tGen + H.length * (B_P + B_Q + B_C)`. -/
theorem totalVerifyCost_le {n : Nat} (M : CostModel n) (H : List (Fin n → Rat))
    (B_P B_Q B_C : Nat)
    (hP : ∀ x ∈ H, M.tEvalP x ≤ B_P)
    (hQ : ∀ x ∈ H, M.tEvalQ x ≤ B_Q)
    (hC : ∀ x ∈ H, M.tCompare x ≤ B_C) :
    totalVerifyCost M H ≤ M.tAnalysis + M.tGen + H.length * (B_P + B_Q + B_C) := by
  unfold totalVerifyCost
  have hsum : (H.map (pointVerifyCost M)).sum ≤ H.length * (B_P + B_Q + B_C) := by
    apply list_sum_map_le_mul H (pointVerifyCost M) (B_P + B_Q + B_C)
    intro x hx
    unfold pointVerifyCost
    have := hP x hx
    have := hQ x hx
    have := hC x hx
    omega
  omega

/-- Verification cost decomposition specialized to the universal hitting set `hittingSet n d s`,
    combining `totalVerifyCost_le` with the polynomial cardinality bound `hittingSet_length_le_poly`. -/
theorem hittingSet_totalVerifyCost_le {n d s : Nat} (M : CostModel n)
    (B_P B_Q B_C : Nat)
    (hP : ∀ x ∈ hittingSet n d s, M.tEvalP x ≤ B_P)
    (hQ : ∀ x ∈ hittingSet n d s, M.tEvalQ x ≤ B_Q)
    (hC : ∀ x ∈ hittingSet n d s, M.tCompare x ≤ B_C) :
    totalVerifyCost M (hittingSet n d s) ≤
      M.tAnalysis + M.tGen +
        (4 * s ^ 3 * n * Algebra.bitWidth d + 2 * s) * (B_P + B_Q + B_C) := by
  have h1 := totalVerifyCost_le M (hittingSet n d s) B_P B_Q B_C hP hQ hC
  have h2 := Nat.mul_le_mul_right (B_P + B_Q + B_C) (hittingSet_length_le_poly n d s)
  omega

end VerifiedDifferentialTesting.HittingSet
