import VerifiedDifferentialTesting.Algebra.Substitution

/-!
# Universal Multivariate Deterministic Hitting Set `H_{n,d,s}` (Roadmap Section 5 / P2.5)

Constructs the universal, black-box deterministic hitting set `hittingSet n d s : List (Fin n → Rat)`
for `n`-variate `(d, s)`-bounded-sparse differential testing (whose difference polynomial is
`(d, 2 * s)`-bounded-sparse):

- `testPoint n d p j`: the rational point `i ↦ (2 ^ j) ^ ((d + 1)^i mod p) = 2 ^ (j * ((d + 1)^i mod p))`
- `hittingSetForPrime n d s p`: `[testPoint n d p j | j ∈ [0, ..., 2 * s - 1]]`
- `hittingSet n d s`: union (via `flatMap`) of `hittingSetForPrime n d s p` over
  `p ∈ Algebra.firstPrimes (Algebra.primeCount n d (2 * s))`

Proves:
- `testPoint_eq_substPoint`: `testPoint n d p j = Algebra.substPoint n d p ((2 : Rat) ^ j)`
- `testPoint_eq_two_pow_mul`: `testPoint n d p j i = (2 : Rat) ^ (j * Algebra.weight d p i)`
- `mem_hittingSetForPrime_iff` and `mem_hittingSet_iff`: exact membership characterizations.

Note that `hittingSet n d s` depends ONLY on the public parameters `(n, d, s)` and does not
inspect any unknown monomial support or coefficients.

Zero external dependencies: pure Lean 4.36.0.
-/

namespace VerifiedDifferentialTesting.HittingSet

private theorem rat_pow_mul (a : Rat) (m k : Nat) :
    (a ^ m) ^ k = a ^ (m * k) := by
  induction k with
  | zero => simp [Rat.pow_zero]
  | succ k ih =>
    rw [Rat.pow_succ, ih, Nat.mul_succ, rat_pow_add]

/-- Single deterministic test point `x_{p, j} ∈ Rat^n` with coordinates
    `i ↦ (2 ^ j) ^ ((d + 1)^i mod p)`. (Roadmap P2.5) -/
def testPoint (n d p j : Nat) : Fin n → Rat :=
  fun i => ((2 : Rat) ^ j) ^ Algebra.weight d p i

/-- `testPoint n d p j` is the substitution curve point `Algebra.substPoint n d p (2 ^ j)`. -/
theorem testPoint_eq_substPoint (n d p j : Nat) :
    testPoint n d p j = Algebra.substPoint n d p ((2 : Rat) ^ j) := rfl

/-- Coordinatewise power-of-2 form: `testPoint n d p j i = (2 : Rat) ^ (j * Algebra.weight d p i)`. -/
theorem testPoint_eq_two_pow_mul (n d p j : Nat) (i : Fin n) :
    testPoint n d p j i = (2 : Rat) ^ (j * Algebra.weight d p i) :=
  rat_pow_mul (2 : Rat) j (Algebra.weight d p i)

/-- The `2 * s` deterministic test points associated with a single prime `p`. -/
def hittingSetForPrime (n d s p : Nat) : List (Fin n → Rat) :=
  (List.range (2 * s)).map (fun j => testPoint n d p j)

/-- Universal black-box deterministic hitting set `H_{n,d,s}` for `(d, s)`-bounded-sparse
    differential testing over `n` rational variables. Depends only on `(n, d, s)`. (Roadmap P2.5) -/
def hittingSet (n d s : Nat) : List (Fin n → Rat) :=
  (Algebra.firstPrimes (Algebra.primeCount n d (2 * s))).flatMap (hittingSetForPrime n d s)

/-- Exact membership characterization for `hittingSetForPrime`. -/
theorem mem_hittingSetForPrime_iff {n d s p : Nat} {x : Fin n → Rat} :
    x ∈ hittingSetForPrime n d s p ↔ ∃ j < 2 * s, x = testPoint n d p j := by
  unfold hittingSetForPrime
  rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, List.mem_range.mp hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, List.mem_range.mpr hj, rfl⟩

/-- Exact membership characterization for the universal hitting set `hittingSet n d s`. -/
theorem mem_hittingSet_iff {n d s : Nat} {x : Fin n → Rat} :
    x ∈ hittingSet n d s ↔
      ∃ p ∈ Algebra.firstPrimes (Algebra.primeCount n d (2 * s)),
        ∃ j < 2 * s, x = testPoint n d p j := by
  unfold hittingSet
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, hx⟩
    rcases mem_hittingSetForPrime_iff.mp hx with ⟨j, hj, rfl⟩
    exact ⟨p, hp, j, hj, rfl⟩
  · rintro ⟨p, hp, j, hj, rfl⟩
    exact ⟨p, hp, mem_hittingSetForPrime_iff.mpr ⟨j, hj, rfl⟩⟩

/-- Direct introduction rule for membership in `hittingSet n d s`. -/
theorem testPoint_mem_hittingSet {n d s p j : Nat}
    (hp : p ∈ Algebra.firstPrimes (Algebra.primeCount n d (2 * s)))
    (hj : j < 2 * s) :
    testPoint n d p j ∈ hittingSet n d s :=
  mem_hittingSet_iff.mpr ⟨p, hp, j, hj, rfl⟩

end VerifiedDifferentialTesting.HittingSet
