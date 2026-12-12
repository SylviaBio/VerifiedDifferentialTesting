import VerifiedDifferentialTesting.Algebra.Kronecker

/-!
# Prime Separation and Distinct Prime Divisor Bounds (Roadmap Tasks T05 & T06)

Zero-dependency Lean 4.36.0 development of:
1. Primality `IsPrime`, computable `O(√p)` checker `isPrimeBool`, and equivalence `isPrimeBool_iff`.
2. Euclid's lemma (`IsPrime.dvd_mul`, `IsPrime.dvd_list_prod`) and Euclid's theorem
   (`exists_infinite_primes`).
3. **T05**: Distinct prime factor count bounds (`prod_primes_dvd`, `two_pow_le_prod_primes`,
   `card_prime_divisors_lt`, `card_prime_divisors_le`).
4. Computable prime generator (`nextPrime`, `firstPrimes`) proved to produce the exact first
   `K` primes in strictly increasing order, together with an elementary Chebyshev-style
   upper bound `∀ p ∈ firstPrimes K, p ≤ 8 * K * (bitWidth K + 1)` (supporting T11B).
5. **T06**: Universal prime list separation theorem (`exists_separating_prime`) and its
   simultaneous family generalization (`exists_separating_prime_family`) for T17/T19a.
-/

namespace VerifiedDifferentialTesting.Algebra

/-! ## Section 1: Primality and Computable Decision Procedure -/

/-- A natural number `p` is prime iff `p ≥ 2` and its only divisors are `1` and `p`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ k, k ∣ p → k = 1 ∨ k = p

theorem IsPrime.two_le {p : Nat} (hp : IsPrime p) : 2 ≤ p := hp.1

theorem IsPrime.pos {p : Nat} (hp : IsPrime p) : 0 < p := Nat.lt_of_lt_of_le (by decide) hp.1

theorem IsPrime.ne_zero {p : Nat} (hp : IsPrime p) : p ≠ 0 := Nat.ne_of_gt hp.pos

theorem IsPrime.ne_one {p : Nat} (hp : IsPrime p) : p ≠ 1 := by
  have := hp.1; omega

theorem IsPrime.not_dvd_one {p : Nat} (hp : IsPrime p) : ¬ (p ∣ 1) := by
  intro h
  have := Nat.le_of_dvd (by decide) h
  have := hp.1
  omega

/-- Trial division helper: returns `true` iff no `j` with `k ≤ j` and `j * j ≤ p` divides `p`
    (assuming `k ≥ 2`). -/
private def hasNoDivisorFrom (p k : Nat) : Bool :=
  if k < 2 then false
  else if k * k > p then true
  else if p % k == 0 then false
  else hasNoDivisorFrom p (k + 1)
termination_by p + 1 - k
decreasing_by
  have hle : k * k ≤ p := Nat.not_lt.mp ‹¬ k * k > p›
  have hk2 : 2 ≤ k := Nat.not_lt.mp ‹¬ k < 2›
  have hkp : k ≤ p := Nat.le_trans (Nat.le_trans (by omega : k ≤ k * 2) (Nat.mul_le_mul_left k hk2)) hle
  omega

private theorem hasNoDivisorFrom_eq_true_iff (p k : Nat) (hk : 2 ≤ k) :
    hasNoDivisorFrom p k = true ↔ ∀ j, k ≤ j → j * j ≤ p → ¬ (j ∣ p) := by
  induction hfuel : p + 1 - k generalizing k with
  | zero =>
    rw [hasNoDivisorFrom]
    have hlt2 : ¬ (k < 2) := Nat.not_lt.mpr hk
    have hgt : k * k > p := by
      have h1 : p + 1 ≤ k := Nat.sub_eq_zero_iff_le.mp hfuel
      have h2 : k * 2 ≤ k * k := Nat.mul_le_mul_left k hk
      omega
    simp only [hlt2, hgt, ↓reduceIte, true_iff]
    intro j hkj hj2
    have h1 : k * k ≤ j * j := Nat.mul_le_mul hkj hkj
    omega
  | succ fuel ih =>
    rw [hasNoDivisorFrom]
    have hlt2 : ¬ (k < 2) := Nat.not_lt.mpr hk
    simp only [hlt2, ↓reduceIte]
    by_cases hgt : k * k > p
    · simp only [hgt, ↓reduceIte, true_iff]
      intro j hkj hj2
      have h1 : k * k ≤ j * j := Nat.mul_le_mul hkj hkj
      omega
    · simp only [hgt, ↓reduceIte]
      have hle : k * k ≤ p := Nat.not_lt.mp hgt
      by_cases hmod : p % k = 0
      · simp only [hmod, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro hall
        exact hall k (Nat.le_refl k) hle (Nat.dvd_of_mod_eq_zero hmod)
      · have hbeq : (p % k == 0) = false := beq_false_of_ne hmod
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        have hkp : k ≤ p :=
          Nat.le_trans (Nat.le_trans (by omega : k ≤ k * 2) (Nat.mul_le_mul_left k hk)) hle
        have hfuel' : p + 1 - (k + 1) = fuel := by omega
        rw [ih (k + 1) (by omega) hfuel']
        constructor
        · intro hall j hkj hj2 hdvd
          rcases Nat.eq_or_lt_of_le hkj with rfl | hlt
          · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
          · exact hall j (Nat.succ_le_of_lt hlt) hj2 hdvd
        · intro hall j hkj hj2
          exact hall j (Nat.le_trans (Nat.le_succ k) hkj) hj2

/-- Computable `O(√p)` primality test. -/
def isPrimeBool (p : Nat) : Bool :=
  decide (2 ≤ p) && hasNoDivisorFrom p 2

/-- Correctness of the computable primality test `isPrimeBool`. -/
theorem isPrimeBool_iff (p : Nat) : isPrimeBool p = true ↔ IsPrime p := by
  unfold isPrimeBool IsPrime
  rw [Bool.and_eq_true, decide_eq_true_iff, hasNoDivisorFrom_eq_true_iff p 2 (Nat.le_refl 2)]
  constructor
  · rintro ⟨hp2, hnodiv⟩
    refine ⟨hp2, fun k hdvd => ?_⟩
    rcases hdvd with ⟨m, hm⟩
    by_cases hk1 : k = 1
    · exact Or.inl hk1
    · by_cases hkp : k = p
      · exact Or.inr hkp
      · exfalso
        have hkpos : 1 ≤ k := by
          cases k with
          | zero => simp at hm; omega
          | succ _ => omega
        have hk2 : 2 ≤ k := by omega
        have hm2 : 2 ≤ m := by
          cases m with
          | zero => simp at hm; omega
          | succ m' =>
            cases m' with
            | zero => simp at hm; exact absurd hm.symm hkp
            | succ _ => omega
        by_cases hkm : k ≤ m
        · have hk2le : k * k ≤ p := by
            rw [hm]; exact Nat.mul_le_mul_left k hkm
          exact hnodiv k hk2 hk2le ⟨m, hm⟩
        · have hmk : m ≤ k := Nat.le_of_lt (Nat.not_le.mp hkm)
          have hm2le : m * m ≤ p := by
            rw [hm]; exact Nat.mul_le_mul_right m hmk
          exact hnodiv m hm2 hm2le ⟨k, by rw [Nat.mul_comm]; exact hm⟩
  · rintro ⟨hp2, hall⟩
    refine ⟨hp2, fun j hj2 hj2le hdvd => ?_⟩
    rcases hall j hdvd with rfl | rfl
    · omega
    · have : j * 2 ≤ j * j := Nat.mul_le_mul_left j hj2
      omega

instance instDecidableIsPrime (p : Nat) : Decidable (IsPrime p) :=
  decidable_of_iff (isPrimeBool p = true) (isPrimeBool_iff p)

/-! ## Section 2: Euclid's Lemma and Infinitely Many Primes -/

/-- Euclid's lemma for `IsPrime`: a prime divides a product iff it divides one of the factors. -/
theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) :
    p ∣ a * b ↔ p ∣ a ∨ p ∣ b := by
  constructor
  · intro hab
    by_cases hpa : p ∣ a
    · exact Or.inl hpa
    · right
      have hgcd_dvd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
      have hgcd_eq_one : Nat.gcd p a = 1 := by
        rcases hp.2 _ hgcd_dvd with h1 | h2
        · exact h1
        · exfalso
          exact hpa (h2 ▸ Nat.gcd_dvd_right p a)
      have hdvd_gcd : p ∣ Nat.gcd (p * b) (a * b) :=
        Nat.dvd_gcd (Nat.dvd_mul_right p b) hab
      rw [Nat.gcd_mul_right, hgcd_eq_one, Nat.one_mul] at hdvd_gcd
      exact hdvd_gcd
  · rintro (ha | hb)
    · exact Nat.dvd_trans ha (Nat.dvd_mul_right a b)
    · exact Nat.dvd_trans hb (Nat.dvd_mul_left b a)

/-- A prime divides a list product iff it divides some element of the list. -/
theorem IsPrime.dvd_list_prod {p : Nat} (hp : IsPrime p) (xs : List Nat) :
    p ∣ xs.prod ↔ ∃ x ∈ xs, p ∣ x := by
  induction xs with
  | nil =>
    simp only [List.prod_nil, List.not_mem_nil, false_and, exists_false, iff_false]
    exact hp.not_dvd_one
  | cons x rest ih =>
    rw [List.prod_cons, hp.dvd_mul, ih]
    constructor
    · rintro (hx | ⟨y, hy, hpy⟩)
      · exact ⟨x, List.mem_cons_self .., hx⟩
      · exact ⟨y, List.mem_cons_of_mem x hy, hpy⟩
    · rintro ⟨y, hy, hpy⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inl hpy
      · exact Or.inr ⟨y, hy', hpy⟩

/-- Every natural number `m ≥ 2` has a prime divisor. -/
theorem exists_prime_dvd (m : Nat) (hm : 2 ≤ m) : ∃ p, IsPrime p ∧ p ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hp : IsPrime m
    · exact ⟨m, hp, Nat.dvd_refl m⟩
    · have hnot : ¬ (∀ k, k ∣ m → k = 1 ∨ k = m) := fun hall => hp ⟨hm, hall⟩
      -- Find a proper divisor directly via `isPrimeBool`
      have hfalse : isPrimeBool m = false := by
        cases h : isPrimeBool m with
        | false => rfl
        | true => exact absurd ((isPrimeBool_iff m).mp h) hp
      have hdiv : ∃ k, 2 ≤ k ∧ k < m ∧ k ∣ m := by
        -- Use a bounded search on `k ∈ [2, m - 1]`
        have hsearch : ∀ b, b ≤ m → (∃ k, 2 ≤ k ∧ k < b ∧ k ∣ m) ∨ (∀ k, 2 ≤ k → k < b → ¬ (k ∣ m)) := by
          intro b
          induction b with
          | zero => intro _; exact Or.inr (fun _ _ h => by omega)
          | succ b ihb =>
            intro hb
            rcases ihb (by omega) with ⟨k, hk2, hkb, hd⟩ | hnone
            · exact Or.inl ⟨k, hk2, by omega, hd⟩
            · by_cases h2b : 2 ≤ b
              · by_cases hd : b ∣ m
                · exact Or.inl ⟨b, h2b, Nat.lt_succ_self b, hd⟩
                · exact Or.inr (fun k hk2 hkb => by
                    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hkb) with rfl | hlt
                    · exact hd
                    · exact hnone k hk2 hlt)
              · exact Or.inr (fun k hk2 hkb => by omega)
        rcases hsearch m (Nat.le_refl m) with hfound | hnone
        · exact hfound
        · exfalso
          apply hnot
          intro k hdvd
          by_cases hk0 : k = 0
          · subst hk0; rcases hdvd with ⟨t, ht⟩; simp at ht; omega
          · by_cases hk1 : k = 1
            · exact Or.inl hk1
            · by_cases hkm : k = m
              · exact Or.inr hkm
              · have hle : k ≤ m := Nat.le_of_dvd (by omega) hdvd
                exact absurd hdvd (hnone k (by omega) (by omega))
      rcases hdiv with ⟨k, hk2, hkm, hkdvd⟩
      rcases ih k hkm hk2 with ⟨p, hpp, hpk⟩
      exact ⟨p, hpp, Nat.dvd_trans hpk hkdvd⟩

/-- Factorial function `n!`. -/
def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

@[simp] theorem factorial_zero : factorial 0 = 1 := rfl
@[simp] theorem factorial_succ (n : Nat) : factorial (n + 1) = (n + 1) * factorial n := rfl

theorem factorial_pos (n : Nat) : 1 ≤ factorial n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
    rw [factorial_succ]
    have : 1 * 1 ≤ (n + 1) * factorial n := Nat.mul_le_mul (Nat.succ_pos n) ih
    omega

theorem dvd_factorial {k n : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ n) : k ∣ factorial n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [factorial_succ]
    rcases Nat.eq_or_lt_of_le hkn with rfl | hlt
    · exact Nat.dvd_mul_right (n + 1) (factorial n)
    · exact Nat.dvd_trans (ih (Nat.le_of_lt_succ hlt)) (Nat.dvd_mul_left (factorial n) (n + 1))

/-- Euclid's theorem: for every `n`, there exists a prime `p > n`. -/
theorem exists_infinite_primes (n : Nat) : ∃ p, n < p ∧ IsPrime p := by
  have hm : 2 ≤ factorial n + 1 := Nat.succ_le_succ (factorial_pos n)
  rcases exists_prime_dvd (factorial n + 1) hm with ⟨p, hp, hdvd⟩
  refine ⟨p, ?_, hp⟩
  by_cases hle : p ≤ n
  · exfalso
    have hd1 : p ∣ factorial n := dvd_factorial (Nat.le_trans (by decide) hp.1) hle
    have hd2 : p ∣ 1 := by
      rcases hd1 with ⟨a, ha⟩
      rcases hdvd with ⟨b, hb⟩
      refine ⟨b - a, ?_⟩
      rw [Nat.mul_sub_left_distrib, ← ha, ← hb]
      omega
    exact hp.not_dvd_one hd2
  · exact Nat.lt_of_not_le hle

/-! ## Section 3: T05 — Distinct Prime Factor Count Bounds -/

/-- If `ps` is a duplicate-free list of primes all dividing `M`, then `ps.prod ∣ M`. (T05) -/
theorem prod_primes_dvd (ps : List Nat) (M : Nat)
    (hnodup : ps.Nodup) (h : ∀ p ∈ ps, IsPrime p ∧ p ∣ M) : ps.prod ∣ M := by
  induction ps with
  | nil =>
    rw [List.prod_nil]
    exact Nat.one_dvd M
  | cons p rest ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hp_not_mem, hrest_nodup⟩
    have hp : IsPrime p ∧ p ∣ M := h p (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, IsPrime q ∧ q ∣ M := fun q hq => h q (List.mem_cons_of_mem p hq)
    have hrest_dvd : rest.prod ∣ M := ih hrest_nodup hrest
    rcases hrest_dvd with ⟨t, ht⟩
    have hp_not_dvd_rest : ¬ (p ∣ rest.prod) := by
      intro hdvd
      rcases (hp.1.dvd_list_prod rest).mp hdvd with ⟨q, hq_mem, hpq⟩
      have hq_prime : IsPrime q := (hrest q hq_mem).1
      rcases hq_prime.2 p hpq with hp1 | rfl
      · exact hp.1.ne_one hp1
      · exact hp_not_mem hq_mem
    have hp_dvd_t : p ∣ t := by
      have hp_dvd_mul : p ∣ rest.prod * t := ht ▸ hp.2
      rcases (hp.1.dvd_mul).mp hp_dvd_mul with h1 | h2
      · exact absurd h1 hp_not_dvd_rest
      · exact h2
    rcases hp_dvd_t with ⟨u, hu⟩
    rw [List.prod_cons]
    refine ⟨u, ?_⟩
    rw [ht, hu, ← Nat.mul_assoc, Nat.mul_comm rest.prod p, Nat.mul_assoc]

/-- The product of `k` primes is at least `2 ^ k`. (T05) -/
theorem two_pow_le_prod_primes (ps : List Nat) (hp : ∀ p ∈ ps, IsPrime p) :
    2 ^ ps.length ≤ ps.prod := by
  induction ps with
  | nil => simp
  | cons p rest ih =>
    rw [List.length_cons, List.prod_cons, Nat.pow_succ, Nat.mul_comm (2 ^ rest.length) 2]
    have hp2 : 2 ≤ p := (hp p (List.mem_cons_self ..)).1
    have hrest : 2 ^ rest.length ≤ rest.prod := ih (fun q hq => hp q (List.mem_cons_of_mem p hq))
    exact Nat.mul_le_mul hp2 hrest

private theorem lt_of_two_pow_lt {a b : Nat} (h : 2 ^ a < 2 ^ b) : a < b := by
  by_cases hle : b ≤ a
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) hle
    omega
  · exact Nat.lt_of_not_le hle

private theorem le_of_two_pow_le {a b : Nat} (h : 2 ^ a ≤ 2 ^ b) : a ≤ b := by
  by_cases hlt : b < a
  · have hle : b + 1 ≤ a := hlt
    have h1 : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) hle
    have h2 : 0 < 2 ^ b := Nat.pow_pos (by decide)
    rw [Nat.pow_succ] at h1
    omega
  · exact Nat.le_of_not_lt hlt

/-- Strict distinct prime divisor count bound (T05):
    if `1 ≤ M < 2 ^ k`, then any duplicate-free list of prime divisors of `M` has length `< k`. -/
theorem card_prime_divisors_lt (M k : Nat) (ps : List Nat)
    (hM : 1 ≤ M) (hlt : M < 2 ^ k) (hnodup : ps.Nodup)
    (h : ∀ p ∈ ps, IsPrime p ∧ p ∣ M) : ps.length < k := by
  have hdvd : ps.prod ∣ M := prod_primes_dvd ps M hnodup h
  have hleM : ps.prod ≤ M := Nat.le_of_dvd (Nat.lt_of_lt_of_le (by decide) hM) hdvd
  have h2pow : 2 ^ ps.length ≤ ps.prod := two_pow_le_prod_primes ps (fun p hp => (h p hp).1)
  exact lt_of_two_pow_lt (Nat.lt_of_le_of_lt (Nat.le_trans h2pow hleM) hlt)

/-- Non-strict distinct prime divisor count bound (T05):
    if `1 ≤ M ≤ 2 ^ k`, then any duplicate-free list of prime divisors of `M` has length `≤ k`. -/
theorem card_prime_divisors_le (M k : Nat) (ps : List Nat)
    (hM : 1 ≤ M) (hle : M ≤ 2 ^ k) (hnodup : ps.Nodup)
    (h : ∀ p ∈ ps, IsPrime p ∧ p ∣ M) : ps.length ≤ k := by
  have hdvd : ps.prod ∣ M := prod_primes_dvd ps M hnodup h
  have hleM : ps.prod ≤ M := Nat.le_of_dvd (Nat.lt_of_lt_of_le (by decide) hM) hdvd
  have h2pow : 2 ^ ps.length ≤ ps.prod := two_pow_le_prod_primes ps (fun p hp => (h p hp).1)
  exact le_of_two_pow_le (Nat.le_trans h2pow (Nat.le_trans hleM hle))

/-! ## Section 4: Computable Prime Generator (`nextPrime`, `firstPrimes`) -/

/-- Step relation used to certify termination of linear upward search for the next prime
    without runtime overhead or classical axioms. -/
private def NextPrimeRel (m n : Nat) : Prop :=
  m = n + 1 ∧ ¬ IsPrime n

private theorem acc_nextPrimeRel_of_bound (d k p : Nat) (hkp : k ≤ p) (hp : IsPrime p)
    (hd : p - k = d) : Acc NextPrimeRel k := by
  induction d generalizing k with
  | zero =>
    apply Acc.intro
    intro m ⟨_, hnot⟩
    have hkeq : k = p := by omega
    exact absurd (hkeq ▸ hp) hnot
  | succ d ih =>
    apply Acc.intro
    intro m ⟨hm, _⟩
    subst hm
    have h1 : k + 1 ≤ p := by omega
    have h2 : p - (k + 1) = d := by omega
    exact ih (k + 1) h1 h2

private theorem acc_nextPrimeRel (k : Nat) : Acc NextPrimeRel k := by
  rcases exists_infinite_primes k with ⟨p, hkp, hp⟩
  exact acc_nextPrimeRel_of_bound (p - k) k p (Nat.le_of_lt hkp) hp rfl

private def nextPrimeAux (k : Nat) (acc : Acc NextPrimeRel k) :
    { p : Nat // k ≤ p ∧ IsPrime p ∧ ∀ q, k ≤ q → q < p → ¬ IsPrime q } :=
  acc.rec
    (motive := fun k _ => { p : Nat // k ≤ p ∧ IsPrime p ∧ ∀ q, k ≤ q → q < p → ¬ IsPrime q })
    (fun k _ ih =>
      if hp : isPrimeBool k = true then
        ⟨k, Nat.le_refl k, (isPrimeBool_iff k).mp hp, fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩
      else
        have hnot : ¬ IsPrime k := fun h => hp ((isPrimeBool_iff k).mpr h)
        let res := ih (k + 1) ⟨rfl, hnot⟩
        ⟨res.1, Nat.le_trans (Nat.le_succ k) res.2.1, res.2.2.1, fun q hkq hqp => by
          rcases Nat.eq_or_lt_of_le hkq with rfl | hlt
          · exact hnot
          · exact res.2.2.2 q (Nat.succ_le_of_lt hlt) hqp⟩)

/-- Computes the smallest prime strictly greater than `n`.
    Uses linear trial-division search from `n + 1` upward (no runtime factorial computation). -/
def nextPrime (n : Nat) : Nat :=
  (nextPrimeAux (n + 1) (acc_nextPrimeRel (n + 1))).val

theorem nextPrime_gt (n : Nat) : n < nextPrime n :=
  Nat.lt_of_succ_le (nextPrimeAux (n + 1) (acc_nextPrimeRel (n + 1))).property.1

theorem nextPrime_prime (n : Nat) : IsPrime (nextPrime n) :=
  (nextPrimeAux (n + 1) (acc_nextPrimeRel (n + 1))).property.2.1

theorem nextPrime_minimal (n q : Nat) (h1 : n < q) (h2 : q < nextPrime n) : ¬ IsPrime q :=
  (nextPrimeAux (n + 1) (acc_nextPrimeRel (n + 1))).property.2.2 q (Nat.succ_le_of_lt h1) h2

theorem nextPrime_le_of_prime {n q : Nat} (h1 : n < q) (hq : IsPrime q) : nextPrime n ≤ q := by
  by_cases hlt : q < nextPrime n
  · exact absurd hq (nextPrime_minimal n q h1 hlt)
  · exact Nat.le_of_not_lt hlt

/-- Computes the first `K` primes strictly greater than `start`, in strictly increasing order. -/
def firstPrimesFrom (start : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 =>
    let p := nextPrime start
    p :: firstPrimesFrom p k

/-- Computes the list of the first `K` primes (`2, 3, 5, 7, ...`) in strictly increasing order. -/
def firstPrimes (K : Nat) : List Nat :=
  firstPrimesFrom 0 K

theorem firstPrimesFrom_length (start K : Nat) : (firstPrimesFrom start K).length = K := by
  induction K generalizing start with
  | zero => rfl
  | succ k ih =>
    simp only [firstPrimesFrom, List.length_cons, ih]

theorem firstPrimes_length (K : Nat) : (firstPrimes K).length = K :=
  firstPrimesFrom_length 0 K

theorem firstPrimesFrom_gt (start K : Nat) :
    ∀ p ∈ firstPrimesFrom start K, start < p := by
  induction K generalizing start with
  | zero => intro p hp; simp [firstPrimesFrom] at hp
  | succ k ih =>
    intro p hp
    simp only [firstPrimesFrom, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact nextPrime_gt start
    · exact Nat.lt_trans (nextPrime_gt start) (ih (nextPrime start) p hp')

theorem firstPrimesFrom_sorted (start K : Nat) :
    (firstPrimesFrom start K).Pairwise (· < ·) := by
  induction K generalizing start with
  | zero => exact List.Pairwise.nil
  | succ k ih =>
    simp only [firstPrimesFrom]
    exact List.Pairwise.cons (fun q hq => firstPrimesFrom_gt (nextPrime start) k q hq)
      (ih (nextPrime start))

/-- `firstPrimes K` is strictly increasing. -/
theorem firstPrimes_sorted (K : Nat) : (firstPrimes K).Pairwise (· < ·) :=
  firstPrimesFrom_sorted 0 K

/-- `firstPrimes K` has no duplicates. -/
theorem firstPrimes_nodup (K : Nat) : (firstPrimes K).Nodup :=
  (firstPrimes_sorted K).imp (fun h => Nat.ne_of_lt h)

theorem firstPrimesFrom_all_prime (start K : Nat) :
    ∀ p ∈ firstPrimesFrom start K, IsPrime p := by
  induction K generalizing start with
  | zero => intro p hp; simp [firstPrimesFrom] at hp
  | succ k ih =>
    intro p hp
    simp only [firstPrimesFrom, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact nextPrime_prime start
    · exact ih (nextPrime start) p hp'

/-- Every element of `firstPrimes K` is prime. -/
theorem firstPrimes_all_prime (K : Nat) : ∀ p ∈ firstPrimes K, IsPrime p :=
  firstPrimesFrom_all_prime 0 K

theorem firstPrimesFrom_complete (start K : Nat) :
    ∀ p q, IsPrime p → start < p → q ∈ firstPrimesFrom start K → p ≤ q →
      p ∈ firstPrimesFrom start K := by
  induction K generalizing start with
  | zero => intro _ _ _ _ hq _; simp [firstPrimesFrom] at hq
  | succ k ih =>
    intro p q hp hsp hq hpq
    simp only [firstPrimesFrom, List.mem_cons] at hq ⊢
    have hle : nextPrime start ≤ p := nextPrime_le_of_prime hsp hp
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact Or.inl rfl
    · right
      rcases hq with rfl | hq'
      · omega
      · exact ih (nextPrime start) p q hp hlt hq' hpq

/-- Completeness of `firstPrimes K`: it contains every prime `p` bounded above by any element
    of `firstPrimes K` (hence `firstPrimes K` is literally the set of the first `K` primes). -/
theorem firstPrimes_complete (K : Nat) :
    ∀ p q, IsPrime p → q ∈ firstPrimes K → p ≤ q → p ∈ firstPrimes K :=
  fun p q hp hq hpq => firstPrimesFrom_complete 0 K p q hp hp.pos hq hpq

/-! ## Section 5: Elementary Chebyshev Upper Bound on `firstPrimes K` (for T11B)

We prove `∀ p ∈ firstPrimes K, p ≤ 8 * K * (bitWidth K + 1)` via central binomial
coefficients `choose (2 * m) m`, `p`-adic valuation `padicVal`, and Legendre's formula. -/

/-- Binomial coefficient `choose n k`. -/
private def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

private theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hgt : ∀ a b, a < b → choose a b = 0 := by
      intro a
      induction a with
      | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
      | succ a iha =>
        intro b hb
        cases b with
        | zero => omega
        | succ b =>
          simp only [choose, iha b (by omega), iha (b + 1) (by omega), Nat.add_zero]
    simp only [choose, ih, hgt n (n + 1) (Nat.lt_succ_self n), Nat.add_zero]

private theorem choose_mul_fact_mul_fact (n k : Nat) (h : k ≤ n) :
    choose n k * (factorial k * factorial (n - k)) = factorial n := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst hk
    simp [choose]
  | succ n ih =>
    cases k with
    | zero =>
      simp [choose]
    | succ k =>
      rcases Nat.eq_or_lt_of_le h with heq | hlt
      · have hkn : k = n := by omega
        subst hkn
        rw [choose_self, Nat.sub_self, factorial_zero, Nat.mul_one, Nat.one_mul]
      · have hkn : k ≤ n := by omega
        have hk1n : k + 1 ≤ n := by omega
        have hsub : n + 1 - (k + 1) = n - k := by omega
        have hsub' : n - k = (n - (k + 1)) + 1 := by omega
        rw [choose, hsub, Nat.add_mul]
        have hterm1 :
            choose n k * (factorial (k + 1) * factorial (n - k)) =
              (k + 1) * factorial n := by
          rw [factorial_succ k]
          calc
            choose n k * ((k + 1) * factorial k * factorial (n - k))
                = (k + 1) * (choose n k * (factorial k * factorial (n - k))) := by
                  rw [Nat.mul_assoc (k + 1), Nat.mul_left_comm]
            _ = (k + 1) * factorial n := by rw [ih k hkn]
        have hterm2 :
            choose n (k + 1) * (factorial (k + 1) * factorial (n - k)) =
              (n - k) * factorial n := by
          have hfact_sub : factorial (n - k) = (n - k) * factorial (n - (k + 1)) := by
            conv => lhs; rw [hsub']
            rw [factorial_succ, ← hsub']
          rw [hfact_sub]
          calc
            choose n (k + 1) * (factorial (k + 1) * ((n - k) * factorial (n - (k + 1))))
                = (n - k) * (choose n (k + 1) * (factorial (k + 1) * factorial (n - (k + 1)))) := by
                  rw [Nat.mul_left_comm (factorial (k + 1)), Nat.mul_left_comm]
            _ = (n - k) * factorial n := by rw [ih (k + 1) hk1n]
        rw [hterm1, hterm2, ← Nat.add_mul]
        have hsum : (k + 1) + (n - k) = n + 1 := by omega
        rw [hsum, factorial_succ]

private theorem centralBinom_step (n : Nat) :
    2 * choose (2 * n) n ≤ choose (2 * (n + 1)) (n + 1) := by
  have h1 := choose_mul_fact_mul_fact (2 * n) n (by omega)
  have h2 := choose_mul_fact_mul_fact (2 * (n + 1)) (n + 1) (by omega)
  have hsub1 : 2 * n - n = n := by omega
  have hsub2 : 2 * (n + 1) - (n + 1) = n + 1 := by omega
  rw [hsub1] at h1
  rw [hsub2] at h2
  have hfact2n : factorial (2 * (n + 1)) = (2 * n + 2) * (2 * n + 1) * factorial (2 * n) := by
    have heq : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [heq, factorial_succ, factorial_succ, Nat.mul_assoc]
  have hfactn : factorial (n + 1) * factorial (n + 1) =
      (n + 1) * (n + 1) * (factorial n * factorial n) := by
    rw [factorial_succ]
    calc
      (n + 1) * factorial n * ((n + 1) * factorial n)
          = (n + 1) * (factorial n * ((n + 1) * factorial n)) := Nat.mul_assoc _ _ _
      _ = (n + 1) * ((n + 1) * (factorial n * factorial n)) := by
            rw [Nat.mul_left_comm (factorial n) (n + 1) (factorial n)]
      _ = (n + 1) * (n + 1) * (factorial n * factorial n) := (Nat.mul_assoc _ _ _).symm
  rw [hfact2n, hfactn, ← h1] at h2
  have hfn_pos : 0 < factorial n * factorial n :=
    Nat.mul_pos (factorial_pos n) (factorial_pos n)
  have hcancel1 :
      choose (2 * (n + 1)) (n + 1) * ((n + 1) * (n + 1)) =
        (2 * n + 2) * (2 * n + 1) * choose (2 * n) n := by
    apply Nat.eq_of_mul_eq_mul_right hfn_pos
    calc
      choose (2 * (n + 1)) (n + 1) * ((n + 1) * (n + 1)) * (factorial n * factorial n)
          = choose (2 * (n + 1)) (n + 1) * ((n + 1) * (n + 1) * (factorial n * factorial n)) :=
            Nat.mul_assoc _ _ _
      _ = (2 * n + 2) * (2 * n + 1) * (choose (2 * n) n * (factorial n * factorial n)) := h2
      _ = (2 * n + 2) * (2 * n + 1) * choose (2 * n) n * (factorial n * factorial n) :=
            (Nat.mul_assoc _ _ _).symm
  have hcancel2 :
      (n + 1) * choose (2 * (n + 1)) (n + 1) = 2 * (2 * n + 1) * choose (2 * n) n := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n)
    have h2n2 : 2 * n + 2 = 2 * (n + 1) := by omega
    calc
      (n + 1) * choose (2 * (n + 1)) (n + 1) * (n + 1)
          = choose (2 * (n + 1)) (n + 1) * ((n + 1) * (n + 1)) := by
            rw [Nat.mul_comm (n + 1) (choose _ _), Nat.mul_assoc]
      _ = (2 * n + 2) * (2 * n + 1) * choose (2 * n) n := hcancel1
      _ = 2 * (n + 1) * (2 * n + 1) * choose (2 * n) n := by rw [h2n2]
      _ = 2 * (2 * n + 1) * choose (2 * n) n * (n + 1) := by
            rw [Nat.mul_assoc 2 (n + 1), Nat.mul_comm (n + 1) (2 * n + 1), ← Nat.mul_assoc 2,
              Nat.mul_assoc (2 * (2 * n + 1)), Nat.mul_comm (n + 1) (choose _ _),
              ← Nat.mul_assoc]
  have hle_mul : (n + 1) * (2 * choose (2 * n) n) ≤ (n + 1) * choose (2 * (n + 1)) (n + 1) := by
    rw [hcancel2]
    have h1' : (n + 1) * (2 * choose (2 * n) n) = 2 * (n + 1) * choose (2 * n) n := by
      rw [Nat.mul_left_comm, ← Nat.mul_assoc]
    rw [h1']
    have hle_coeff : 2 * (n + 1) ≤ 2 * (2 * n + 1) := by omega
    exact Nat.mul_le_mul_right (choose (2 * n) n) hle_coeff
  exact Nat.le_of_mul_le_mul_left hle_mul (Nat.succ_pos n)

private theorem two_pow_le_centralBinom (n : Nat) : 2 ^ n ≤ choose (2 * n) n := by
  induction n with
  | zero => simp [choose]
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 ih) (centralBinom_step n)

/-- `p`-adic valuation of `m`: largest `e` such that `p ^ e ∣ m` (when `2 ≤ p`, `1 ≤ m`). -/
private def padicVal (p m : Nat) : Nat :=
  if h : 2 ≤ p ∧ 1 ≤ m ∧ m % p = 0 then
    1 + padicVal p (m / p)
  else 0
termination_by m
decreasing_by
  exact Nat.div_lt_self h.2.1 (by omega)

private theorem padicVal_pow_dvd (p m : Nat) (hp : 2 ≤ p) (hm : 1 ≤ m) :
    p ^ padicVal p m ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [padicVal]
    by_cases hmod : m % p = 0
    · have hc : 2 ≤ p ∧ 1 ≤ m ∧ m % p = 0 := ⟨hp, hm, hmod⟩
      simp only [hc, and_self, ↓reduceDIte]
      have hdiv_lt : m / p < m := Nat.div_lt_self hm (by omega)
      have hdiv_pos : 1 ≤ m / p := by
        have hmul : p * (m / p) = m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
        cases hq : m / p with
        | zero => rw [hq] at hmul; simp at hmul; omega
        | succ _ => omega
      have hih := ih (m / p) hdiv_lt hdiv_pos
      rcases hih with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      rw [Nat.pow_add, Nat.pow_one, Nat.mul_assoc, ← ht,
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)]
    · have hc : ¬ (2 ≤ p ∧ 1 ≤ m ∧ m % p = 0) := fun h => hmod h.2.2
      simp only [hc, ↓reduceDIte, Nat.pow_zero]
      exact Nat.one_dvd m

private theorem not_pow_succ_dvd_of_padicVal (p m : Nat) (hp : 2 ≤ p) (hm : 1 ≤ m) :
    ¬ (p ^ (padicVal p m + 1) ∣ m) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [padicVal]
    by_cases hmod : m % p = 0
    · have hc : 2 ≤ p ∧ 1 ≤ m ∧ m % p = 0 := ⟨hp, hm, hmod⟩
      simp only [hc, and_self, ↓reduceDIte]
      have hdiv_lt : m / p < m := Nat.div_lt_self hm (by omega)
      have hdiv_pos : 1 ≤ m / p := by
        have hmul : p * (m / p) = m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
        cases hq : m / p with
        | zero => rw [hq] at hmul; simp at hmul; omega
        | succ _ => omega
      intro hdvd
      apply ih (m / p) hdiv_lt hdiv_pos
      rcases hdvd with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hpow : p ^ (1 + padicVal p (m / p) + 1) = p * p ^ (padicVal p (m / p) + 1) := by
        rw [Nat.add_assoc, Nat.pow_add, Nat.pow_one]
      rw [hpow, Nat.mul_assoc] at ht
      have hmul : p * (m / p) = m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
      have ht' : p * (m / p) = p * (p ^ (padicVal p (m / p) + 1) * t) := hmul.trans ht
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) ht'
    · have hc : ¬ (2 ≤ p ∧ 1 ≤ m ∧ m % p = 0) := fun h => hmod h.2.2
      simp only [hc, ↓reduceDIte, Nat.zero_add, Nat.pow_one]
      intro hdvd
      exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

private theorem le_padicVal_of_pow_dvd {p m e : Nat} (hp : 2 ≤ p) (hm : 1 ≤ m) (h : p ^ e ∣ m) :
    e ≤ padicVal p m := by
  by_cases hgt : padicVal p m < e
  · exfalso
    have hle : padicVal p m + 1 ≤ e := hgt
    have hd1 : p ^ (padicVal p m + 1) ∣ p ^ e := by
      refine ⟨p ^ (e - (padicVal p m + 1)), ?_⟩
      rw [← Nat.pow_add, Nat.add_sub_of_le hle]
    exact not_pow_succ_dvd_of_padicVal p m hp hm (Nat.dvd_trans hd1 h)
  · exact Nat.le_of_not_lt hgt

private theorem padicVal_le_of_dvd {p a b : Nat} (hp : 2 ≤ p) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hdvd : a ∣ b) : padicVal p a ≤ padicVal p b :=
  le_padicVal_of_pow_dvd hp hb (Nat.dvd_trans (padicVal_pow_dvd p a hp ha) hdvd)

private theorem padicVal_mul {p a b : Nat} (hp : IsPrime p) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    padicVal p (a * b) = padicVal p a + padicVal p b := by
  have hab : 1 ≤ a * b := Nat.mul_pos ha hb
  have hge : padicVal p a + padicVal p b ≤ padicVal p (a * b) := by
    apply le_padicVal_of_pow_dvd hp.1 hab
    rcases padicVal_pow_dvd p a hp.1 ha with ⟨a', ha'⟩
    rcases padicVal_pow_dvd p b hp.1 hb with ⟨b', hb'⟩
    refine ⟨a' * b', ?_⟩
    rw [Nat.pow_add]
    calc
      a * b = (p ^ padicVal p a * a') * (p ^ padicVal p b * b') := by rw [← ha', ← hb']
      _ = (p ^ padicVal p a * p ^ padicVal p b) * (a' * b') := by
            rw [Nat.mul_assoc, Nat.mul_left_comm a', ← Nat.mul_assoc]
  have hle : padicVal p (a * b) ≤ padicVal p a + padicVal p b := by
    by_cases hgt : padicVal p a + padicVal p b < padicVal p (a * b)
    · exfalso
      rcases padicVal_pow_dvd p a hp.1 ha with ⟨a', ha'⟩
      rcases padicVal_pow_dvd p b hp.1 hb with ⟨b', hb'⟩
      have hna : ¬ (p ∣ a') := by
        intro ⟨t, ht⟩
        apply not_pow_succ_dvd_of_padicVal p a hp.1 ha
        refine ⟨t, ?_⟩
        rw [Nat.pow_succ, Nat.mul_assoc, ← ht, ← ha']
      have hnb : ¬ (p ∣ b') := by
        intro ⟨t, ht⟩
        apply not_pow_succ_dvd_of_padicVal p b hp.1 hb
        refine ⟨t, ?_⟩
        rw [Nat.pow_succ, Nat.mul_assoc, ← ht, ← hb']
      have hdvd_succ : p ^ (padicVal p a + padicVal p b + 1) ∣ a * b := by
        have hstep : padicVal p a + padicVal p b + 1 ≤ padicVal p (a * b) := hgt
        have hd1 : p ^ (padicVal p a + padicVal p b + 1) ∣ p ^ padicVal p (a * b) := by
          refine ⟨p ^ (padicVal p (a * b) - (padicVal p a + padicVal p b + 1)), ?_⟩
          rw [← Nat.pow_add, Nat.add_sub_of_le hstep]
        exact Nat.dvd_trans hd1 (padicVal_pow_dvd p (a * b) hp.1 hab)
      rcases hdvd_succ with ⟨u, hu⟩
      have hpow_pos : 0 < p ^ (padicVal p a + padicVal p b) := Nat.pow_pos hp.pos
      have hp_dvd_ab' : p ∣ a' * b' := by
        refine ⟨u, ?_⟩
        apply Nat.eq_of_mul_eq_mul_left hpow_pos
        calc
          p ^ (padicVal p a + padicVal p b) * (a' * b')
              = (p ^ padicVal p a * a') * (p ^ padicVal p b * b') := by
                rw [Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm (p ^ padicVal p b), ← Nat.mul_assoc]
          _ = a * b := by rw [← ha', ← hb']
          _ = p ^ (padicVal p a + padicVal p b + 1) * u := hu
          _ = p ^ (padicVal p a + padicVal p b) * (p * u) := by
                rw [Nat.pow_succ, Nat.mul_assoc]
      rcases (hp.dvd_mul).mp hp_dvd_ab' with h1 | h2
      · exact hna h1
      · exact hnb h2
    · exact Nat.le_of_not_lt hgt
  exact Nat.le_antisymm hle hge

/-- Legendre sum `∑_{j ≥ 1} ⌊m / p^j⌋` computed recursively as `m / p + legendreSum p (m / p)`. -/
private def legendreSum (p m : Nat) : Nat :=
  if 2 ≤ p ∧ 1 ≤ m then
    m / p + legendreSum p (m / p)
  else 0
termination_by m
decreasing_by
  exact Nat.div_lt_self (by omega) (by omega)

private theorem legendreSum_zero (p : Nat) : legendreSum p 0 = 0 := by
  rw [legendreSum]; simp

private theorem legendreSum_succ (p m : Nat) (hp : 2 ≤ p) :
    legendreSum p (m + 1) = padicVal p (m + 1) + legendreSum p m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [legendreSum]
    have hc1 : 2 ≤ p ∧ 1 ≤ m + 1 := ⟨hp, Nat.succ_pos m⟩
    simp only [hc1, and_self, ↓reduceIte]
    by_cases hmod : (m + 1) % p = 0
    · have hdvd : p ∣ m + 1 := Nat.dvd_of_mod_eq_zero hmod
      rcases hdvd with ⟨q, hq⟩
      have hq_pos : 1 ≤ q := by
        cases q with
        | zero => simp at hq
        | succ _ => omega
      have hdiv1 : (m + 1) / p = q := by
        rw [hq, Nat.mul_div_cancel_left q (by omega : 0 < p)]
      have hdiv2 : m / p = q - 1 := by
        have hm_eq : m = p * (q - 1) + (p - 1) := by
          have : p * (q - 1) + p = p * q := by
            calc
              p * (q - 1) + p = p * (q - 1) + p * 1 := by rw [Nat.mul_one]
              _ = p * (q - 1 + 1) := (Nat.mul_add p (q - 1) 1).symm
              _ = p * q := by rw [Nat.sub_add_cancel hq_pos]
          omega
        rw [hm_eq, Nat.mul_add_div (by omega : 0 < p), Nat.div_eq_of_lt (by omega : p - 1 < p),
          Nat.add_zero]
      have hval : padicVal p (m + 1) = 1 + padicVal p q := by
        rw [padicVal]
        have hcv : 2 ≤ p ∧ 1 ≤ m + 1 ∧ (m + 1) % p = 0 := ⟨hp, Nat.succ_pos m, hmod⟩
        simp only [hcv, and_self, ↓reduceDIte, hdiv1]
      have hm_pos : 1 ≤ m := by
        have : 2 * 1 ≤ p * q := Nat.mul_le_mul hp hq_pos
        omega
      have hleg_m : legendreSum p m = (q - 1) + legendreSum p (q - 1) := by
        rw [legendreSum]
        have hcm : 2 ≤ p ∧ 1 ≤ m := ⟨hp, hm_pos⟩
        simp only [hcm, and_self, ↓reduceIte, hdiv2]
      have hq_lt : q - 1 < m := by
        have : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp
        omega
      have hq_eq : (q - 1) + 1 = q := Nat.sub_add_cancel hq_pos
      have hih := ih (q - 1) hq_lt
      rw [hq_eq] at hih
      rw [hdiv1, hih, hval, hleg_m]
      omega
    · have hval : padicVal p (m + 1) = 0 := by
        rw [padicVal]
        have hcv : ¬ (2 ≤ p ∧ 1 ≤ m + 1 ∧ (m + 1) % p = 0) := fun h => hmod h.2.2
        simp only [hcv, ↓reduceDIte]
      have hdiv_eq : (m + 1) / p = m / p := by
        have h1 : m = p * (m / p) + m % p := (Nat.div_add_mod m p).symm
        have hlt : m % p + 1 < p := by
          have hle : m % p < p := Nat.mod_lt m (by omega)
          have hne : m % p + 1 ≠ p := by
            intro heq
            apply hmod
            have : m + 1 = p * (m / p + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
            rw [this, Nat.mul_mod_right]
          omega
        have hm1 : m + 1 = p * (m / p) + (m % p + 1) := by omega
        rw [hm1, Nat.mul_add_div (by omega : 0 < p), Nat.div_eq_of_lt hlt, Nat.add_zero]
      rw [hval, Nat.zero_add, hdiv_eq]
      by_cases hm0 : m = 0
      · subst hm0
        rw [Nat.zero_div, legendreSum_zero, Nat.add_zero]
      · have hleg_m : legendreSum p m = m / p + legendreSum p (m / p) := by
          rw [legendreSum]
          have hcm : 2 ≤ p ∧ 1 ≤ m := ⟨hp, by omega⟩
          simp only [hcm, and_self, ↓reduceIte]
        exact hleg_m.symm

/-- Legendre's formula: `padicVal p (factorial m) = legendreSum p m`. -/
private theorem padicVal_factorial {p : Nat} (hp : IsPrime p) (m : Nat) :
    padicVal p (factorial m) = legendreSum p m := by
  induction m with
  | zero =>
    rw [factorial_zero, legendreSum_zero, padicVal]
    have hmod : 1 % p ≠ 0 := by rw [Nat.mod_eq_of_lt (by have := hp.1; omega)]; decide
    have hc : ¬ (2 ≤ p ∧ 1 ≤ 1 ∧ 1 % p = 0) := fun h => hmod h.2.2
    simp only [hc, ↓reduceDIte]
  | succ m ih =>
    rw [factorial_succ, padicVal_mul hp (Nat.succ_pos m) (factorial_pos m), ih,
      legendreSum_succ p m hp.1]

/-- Finite partial sum `∑_{j=1}^{k} ⌊x / p^j⌋`. -/
private def legendreSumPow (p x : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => x / p ^ (k + 1) + legendreSumPow p x k

private theorem legendreSumPow_shift (p x k : Nat) :
    legendreSumPow p (x / p) k + x / p = legendreSumPow p x (k + 1) := by
  induction k with
  | zero =>
    simp [legendreSumPow]
  | succ k ih =>
    simp only [legendreSumPow]
    have hpow : p * p ^ (k + 1) = p ^ (k + 2) := by
      rw [Nat.mul_comm, ← Nat.pow_succ]
    rw [Nat.div_div_eq_div_mul, hpow, Nat.add_assoc, ih]
    rfl

private theorem legendreSum_eq_pow (p x k : Nat) (hp : 2 ≤ p) (hlt : x < p ^ (k + 1)) :
    legendreSum p x = legendreSumPow p x k := by
  induction k generalizing x with
  | zero =>
    rw [Nat.pow_one] at hlt
    rw [legendreSum]
    by_cases hx : 1 ≤ x
    · have hc : 2 ≤ p ∧ 1 ≤ x := ⟨hp, hx⟩
      simp only [hc, and_self, ↓reduceIte, Nat.div_eq_of_lt hlt, legendreSum_zero, Nat.add_zero]
      rfl
    · have hc : ¬ (2 ≤ p ∧ 1 ≤ x) := fun h => hx h.2
      simp only [hc, ↓reduceIte]
      rfl
  | succ k ih =>
    by_cases hx : 1 ≤ x
    · rw [legendreSum]
      have hc : 2 ≤ p ∧ 1 ≤ x := ⟨hp, hx⟩
      simp only [hc, and_self, ↓reduceIte]
      have hdiv_lt : x / p < p ^ (k + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm] at hlt
        exact Nat.div_lt_of_lt_mul hlt
      rw [ih (x / p) hdiv_lt, Nat.add_comm, legendreSumPow_shift]
    · have hx0 : x = 0 := by omega
      subst hx0
      rw [legendreSum_zero]
      have hzero : ∀ t, legendreSumPow p 0 t = 0 := by
        intro t
        induction t with
        | zero => rfl
        | succ t iht => simp [legendreSumPow, iht]
      exact (hzero (k + 1)).symm

private theorem div_two_mul_le (m d : Nat) (hd : 0 < d) :
    (2 * m) / d ≤ 2 * (m / d) + 1 := by
  have hm : m = d * (m / d) + m % d := (Nat.div_add_mod m d).symm
  have hmod : m % d < d := Nat.mod_lt m hd
  have h2m : 2 * m = d * (2 * (m / d)) + 2 * (m % d) := by
    rw [Nat.mul_left_comm d 2 (m / d), ← Nat.mul_add, ← hm]
  rw [h2m, Nat.mul_add_div hd]
  have hlt : 2 * (m % d) < d * 2 := by omega
  have hle1 : (2 * (m % d)) / d ≤ 1 := by
    have : (2 * (m % d)) / d < 2 := Nat.div_lt_of_lt_mul hlt
    omega
  omega

private theorem legendreSumPow_two_mul_le (p m k : Nat) (hp : 2 ≤ p) :
    legendreSumPow p (2 * m) k ≤ 2 * legendreSumPow p m k + k := by
  induction k with
  | zero => simp [legendreSumPow]
  | succ k ih =>
    simp only [legendreSumPow]
    have h1 := div_two_mul_le m (p ^ (k + 1)) (Nat.pow_pos (by omega : 0 < p))
    omega

private theorem exists_pow_bracket (p N : Nat) (hp : 2 ≤ p) (hN : 1 ≤ N) :
    ∃ k, p ^ k ≤ N ∧ N < p ^ (k + 1) := by
  have hex : ∀ b, N < p ^ b → ∃ k, p ^ k ≤ N ∧ N < p ^ (k + 1) := by
    intro b
    induction b with
    | zero => intro h; simp at h; omega
    | succ b ih =>
      intro hlt
      by_cases hle : p ^ b ≤ N
      · exact ⟨b, hle, hlt⟩
      · exact ih (Nat.lt_of_not_le hle)
  have hN_lt_pow : N < p ^ N := by
    have h2 : N < 2 ^ N := Nat.lt_two_pow_self
    exact Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_left hp N)
  exact hex N hN_lt_pow

/-- Every prime power dividing `choose (2 * m) m` is at most `2 * m`. -/
private theorem prime_pow_padicVal_centralBinom_le {p m : Nat} (hp : IsPrime p) (hm : 1 ≤ m) :
    p ^ padicVal p (choose (2 * m) m) ≤ 2 * m := by
  have hcb_pos : 1 ≤ choose (2 * m) m :=
    Nat.le_trans (Nat.pow_pos (by decide : 0 < 2)) (two_pow_le_centralBinom m)
  have hfact := choose_mul_fact_mul_fact (2 * m) m (by omega)
  have hsub : 2 * m - m = m := by omega
  rw [hsub] at hfact
  have hval_eq :
      padicVal p (choose (2 * m) m) + 2 * legendreSum p m = legendreSum p (2 * m) := by
    have h1 := congrArg (padicVal p) hfact
    rw [padicVal_mul hp hcb_pos (Nat.mul_pos (factorial_pos m) (factorial_pos m)),
      padicVal_mul hp (factorial_pos m) (factorial_pos m),
      padicVal_factorial hp m, padicVal_factorial hp (2 * m)] at h1
    omega
  rcases exists_pow_bracket p (2 * m) hp.1 (by omega) with ⟨k, hpk_le, h2m_lt⟩
  have hleg1 : legendreSum p (2 * m) = legendreSumPow p (2 * m) k :=
    legendreSum_eq_pow p (2 * m) k hp.1 h2m_lt
  have hleg2 : legendreSum p m = legendreSumPow p m k :=
    legendreSum_eq_pow p m k hp.1 (Nat.lt_trans (by omega : m < 2 * m) h2m_lt)
  have hbound : legendreSumPow p (2 * m) k ≤ 2 * legendreSumPow p m k + k :=
    legendreSumPow_two_mul_le p m k hp.1
  have hval_le_k : padicVal p (choose (2 * m) m) ≤ k := by omega
  exact Nat.le_trans (Nat.pow_le_pow_right hp.pos hval_le_k) hpk_le

private theorem le_prod_prime_powers (ps : List Nat) (N : Nat) (hN : 1 ≤ N)
    (hprimes : ∀ p ∈ ps, IsPrime p)
    (hcover : ∀ p, IsPrime p → p ∣ N → p ∈ ps) :
    N ≤ (ps.map (fun p => p ^ padicVal p N)).prod := by
  induction ps generalizing N with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    by_cases h2 : 2 ≤ N
    · rcases exists_prime_dvd N h2 with ⟨p, hp, hdvd⟩
      exact absurd (hcover p hp hdvd) (List.not_mem_nil)
    · omega
  | cons p rest ih =>
    simp only [List.map_cons, List.prod_cons]
    have hp : IsPrime p := hprimes p (List.mem_cons_self ..)
    rcases padicVal_pow_dvd p N hp.1 hN with ⟨N', hN'⟩
    have hN'_pos : 1 ≤ N' := by
      cases N' with
      | zero => simp at hN'; omega
      | succ _ => omega
    have hp_not_dvd : ¬ (p ∣ N') := by
      intro ⟨t, ht⟩
      apply not_pow_succ_dvd_of_padicVal p N hp.1 hN
      refine ⟨t, ?_⟩
      rw [Nat.pow_succ, Nat.mul_assoc, ← ht, ← hN']
    have hcover' : ∀ q, IsPrime q → q ∣ N' → q ∈ rest := by
      intro q hq hqdvd
      have hqdvdN : q ∣ N := Nat.dvd_trans hqdvd ⟨p ^ padicVal p N, by rw [Nat.mul_comm, ← hN']⟩
      rcases List.mem_cons.mp (hcover q hq hqdvdN) with rfl | hmem
      · exact absurd hqdvd hp_not_dvd
      · exact hmem
    have hih := ih N' hN'_pos (fun q hq => hprimes q (List.mem_cons_of_mem p hq)) hcover'
    have hmono :
        (rest.map (fun q => q ^ padicVal q N')).prod ≤
          (rest.map (fun q => q ^ padicVal q N)).prod := by
      have hN'_dvd_N : N' ∣ N := ⟨p ^ padicVal p N, by rw [Nat.mul_comm, ← hN']⟩
      have hprod_le : ∀ (l : List Nat) (f g : Nat → Nat),
          (∀ x ∈ l, f x ≤ g x) → (l.map f).prod ≤ (l.map g).prod := by
        intro l f g hfg
        induction l with
        | nil => simp
        | cons x xs ihxs =>
          simp only [List.map_cons, List.prod_cons]
          exact Nat.mul_le_mul (hfg x (List.mem_cons_self ..))
            (ihxs (fun y hy => hfg y (List.mem_cons_of_mem x hy)))
      apply hprod_le
      intro q hq
      have hqp : IsPrime q := hprimes q (List.mem_cons_of_mem p hq)
      exact Nat.pow_le_pow_right hqp.pos (padicVal_le_of_dvd hqp.1 hN'_pos hN hN'_dvd_N)
    calc
      N = p ^ padicVal p N * N' := hN'
      _ ≤ p ^ padicVal p N * (rest.map (fun q => q ^ padicVal q N)).prod :=
        Nat.mul_le_mul_left (p ^ padicVal p N) (Nat.le_trans hih hmono)

private theorem prime_le_of_dvd_factorial {p m : Nat} (hp : IsPrime p) (hdvd : p ∣ factorial m) :
    p ≤ m := by
  induction m with
  | zero =>
    rw [factorial_zero] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | succ m ih =>
    rw [factorial_succ] at hdvd
    rcases (hp.dvd_mul).mp hdvd with h1 | h2
    · exact Nat.le_of_dvd (Nat.succ_pos m) h1
    · exact Nat.le_trans (ih h2) (Nat.le_succ m)

private theorem filter_length_lt_of_exists_false {α : Type} (l : List α) (f : α → Bool)
    (h : ∃ x ∈ l, f x = false) : (l.filter f).length < l.length := by
  induction l with
  | nil => rcases h with ⟨_, hx, _⟩; exact absurd hx List.not_mem_nil
  | cons a rest ih =>
    rcases h with ⟨x, hx, hfx⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · simp only [List.filter_cons, hfx, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hle : (rest.filter f).length ≤ rest.length := List.length_filter_le f rest
      omega
    · have hih := ih ⟨x, hx', hfx⟩
      rw [List.filter_cons, List.length_cons]
      cases f a with
      | true =>
        simp only [↓reduceIte, List.length_cons]
        omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega

private theorem prod_map_le_pow {α : Type} (l : List α) (f : α → Nat) (B : Nat)
    (h : ∀ x ∈ l, f x ≤ B) : (l.map f).prod ≤ B ^ l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.pow_succ,
      Nat.mul_comm (B ^ rest.length) B]
    exact Nat.mul_le_mul (h a (List.mem_cons_self ..))
      (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

/-- Explicit elementary `O(K log(K + 1))` upper bound on every prime in `firstPrimes K`
    (key analytic ingredient for T11B input bit-length complexity). -/
theorem firstPrimes_le_bound (K : Nat) :
    ∀ p ∈ firstPrimes K, p ≤ 8 * K * (bitWidth K + 1) := by
  cases K with
  | zero =>
    intro p hp
    simp [firstPrimes, firstPrimesFrom] at hp
  | succ K' =>
    let K := K' + 1
    let b := bitWidth K + 1
    let m := 4 * K * b
    intro q hq
    by_cases hle : q ≤ 2 * m
    · have h2m_eq : 2 * m = 8 * K * (bitWidth K + 1) := by
        change 2 * (4 * K * b) = 8 * K * b
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.le_trans hle (Nat.le_of_eq h2m_eq)
    · exfalso
      have hq_gt : 2 * m < q := Nat.lt_of_not_le hle
      have hm_pos : 1 ≤ m := by
        have hb : 1 ≤ b := Nat.succ_pos _
        have hK : 1 ≤ K := Nat.succ_pos _
        have hKb : 1 ≤ K * b := Nat.mul_pos hK hb
        change 1 ≤ 4 * K * b
        rw [Nat.mul_assoc]
        exact Nat.mul_pos (by decide : 0 < 4) hKb
      let ps := (firstPrimes K).filter (fun p => decide (p ≤ 2 * m))
      have hps_lt : ps.length < K := by
        have hlen := firstPrimes_length K
        rw [← hlen]
        apply filter_length_lt_of_exists_false
        exact ⟨q, hq, decide_eq_false (Nat.not_le.mpr hq_gt)⟩
      have hps_le : ps.length ≤ K - 1 := by omega
      have hcb_pos : 1 ≤ choose (2 * m) m :=
        Nat.le_trans (Nat.pow_pos (by decide : 0 < 2)) (two_pow_le_centralBinom m)
      have hcb_dvd_fact : choose (2 * m) m ∣ factorial (2 * m) := by
        have hfact := choose_mul_fact_mul_fact (2 * m) m (by omega)
        exact ⟨factorial m * factorial (2 * m - m), hfact.symm⟩
      have hcover : ∀ p, IsPrime p → p ∣ choose (2 * m) m → p ∈ ps := by
        intro p hp hdvd
        have hp_le_2m : p ≤ 2 * m :=
          prime_le_of_dvd_factorial hp (Nat.dvd_trans hdvd hcb_dvd_fact)
        have hp_mem : p ∈ firstPrimes K :=
          firstPrimes_complete K p q hp hq (Nat.le_of_lt (Nat.lt_of_le_of_lt hp_le_2m hq_gt))
        exact List.mem_filter.mpr ⟨hp_mem, decide_eq_true hp_le_2m⟩
      have hprimes_ps : ∀ p ∈ ps, IsPrime p := by
        intro p hp
        exact firstPrimes_all_prime K p (List.mem_filter.mp hp).1
      have hcb_le_prod :
          choose (2 * m) m ≤ (ps.map (fun p => p ^ padicVal p (choose (2 * m) m))).prod :=
        le_prod_prime_powers ps (choose (2 * m) m) hcb_pos hprimes_ps hcover
      have hprod_le_pow :
          (ps.map (fun p => p ^ padicVal p (choose (2 * m) m))).prod ≤ (2 * m) ^ ps.length :=
        prod_map_le_pow ps (fun p => p ^ padicVal p (choose (2 * m) m)) (2 * m)
          (fun p hp => prime_pow_padicVal_centralBinom_le (hprimes_ps p hp) hm_pos)
      have h2m_pos : 1 ≤ 2 * m := by omega
      have hpow_le : (2 * m) ^ ps.length ≤ (2 * m) ^ (K - 1) :=
        Nat.pow_le_pow_right h2m_pos hps_le
      have hlower : 2 ^ m ≤ (2 * m) ^ (K - 1) :=
        Nat.le_trans (two_pow_le_centralBinom m)
          (Nat.le_trans hcb_le_prod (Nat.le_trans hprod_le_pow hpow_le))
      -- Now show `(2 * m) ^ (K - 1) < 2 ^ m`, contradiction!
      have hbw_pos : 1 ≤ bitWidth K := by
        have hne : bitWidth K ≠ 0 := by
          intro hz
          have := (bitWidth_eq_zero_iff K).mp hz
          omega
        omega
      have hb2 : 2 ≤ b := by omega
      have h2K_le : 2 * K ≤ 2 ^ b := by
        have hK1 : K + 1 ≤ 2 ^ bitWidth K := succ_le_two_pow_bitWidth K
        have hpow : 2 ^ b = 2 * 2 ^ bitWidth K := by
          change 2 ^ (bitWidth K + 1) = 2 * 2 ^ bitWidth K
          rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have hb_le : b ≤ 2 ^ b := Nat.le_of_lt Nat.lt_two_pow_self
      have h2m_le : 2 * m ≤ 2 ^ (2 * b + 2) := by
        have h2m_rew : 2 * m = 4 * (2 * K) * b := by
          change 2 * (4 * K * b) = 4 * (2 * K) * b
          rw [← Nat.mul_assoc 2 (4 * K) b, ← Nat.mul_assoc 2 4 K, Nat.mul_comm 2 4,
            Nat.mul_assoc 4 2 K]
        calc
          2 * m = 4 * (2 * K) * b := h2m_rew
          _ ≤ 4 * (2 ^ b) * (2 ^ b) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 h2K_le) hb_le
          _ = 2 ^ 2 * 2 ^ b * 2 ^ b := by rfl
          _ = 2 ^ (2 * b + 2) := by
            rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
            congr 1
            omega
      have hexp_lt : (2 * b + 2) * (K - 1) < m := by
        have h1 : 2 * b + 2 < 4 * b := by omega
        have h2 : (2 * b + 2) * (K - 1) ≤ (4 * b) * (K - 1) :=
          Nat.mul_le_mul_right (K - 1) (Nat.le_of_lt h1)
        have h3 : (4 * b) * (K - 1) < (4 * b) * K := by
          have hsub : (4 * b) * (K - 1) + 4 * b = (4 * b) * K := by
            calc
              (4 * b) * (K - 1) + 4 * b = (4 * b) * (K - 1) + (4 * b) * 1 := by rw [Nat.mul_one]
              _ = (4 * b) * (K - 1 + 1) := (Nat.mul_add (4 * b) (K - 1) 1).symm
              _ = (4 * b) * K := by rw [Nat.sub_add_cancel (Nat.succ_pos K')]
          omega
        have h4 : (4 * b) * K = m := by
          change (4 * b) * K = 4 * K * b
          rw [Nat.mul_assoc, Nat.mul_comm b K, ← Nat.mul_assoc]
        omega
      have hupper : (2 * m) ^ (K - 1) < 2 ^ m := by
        calc
          (2 * m) ^ (K - 1) ≤ (2 ^ (2 * b + 2)) ^ (K - 1) :=
            Nat.pow_le_pow_left h2m_le (K - 1)
          _ = 2 ^ ((2 * b + 2) * (K - 1)) := (Nat.pow_mul 2 (2 * b + 2) (K - 1)).symm
          _ < 2 ^ m := Nat.pow_lt_pow_right (by decide : 1 < 2) hexp_lt
      omega

/-! ## Section 6: T06 — Universal Prime List Separation Theorem -/

/-- Absolute difference `|a - b|` on `Nat`. -/
def natDist (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

theorem natDist_comm (a b : Nat) : natDist a b = natDist b a := by
  unfold natDist
  by_cases h1 : a ≤ b
  · by_cases h2 : b ≤ a
    · have : a = b := Nat.le_antisymm h1 h2
      subst this; simp
    · simp [h1, h2]
  · have h2 : b ≤ a := Nat.le_of_lt (Nat.not_le.mp h1)
    simp [h1, h2]

theorem natDist_eq_zero_iff (a b : Nat) : natDist a b = 0 ↔ a = b := by
  unfold natDist
  split <;> omega

theorem natDist_pos_of_ne {a b : Nat} (h : a ≠ b) : 1 ≤ natDist a b := by
  have hne : natDist a b ≠ 0 := fun hz => h ((natDist_eq_zero_iff a b).mp hz)
  omega

theorem natDist_lt_of_lt {a b B : Nat} (ha : a < B) (hb : b < B) : natDist a b < B := by
  unfold natDist
  split <;> omega

/-- Divisibility of `natDist a b` by `p` is equivalent to `a ≡ b (mod p)`. -/
theorem dvd_natDist_iff_mod_eq (p a b : Nat) : p ∣ natDist a b ↔ a % p = b % p := by
  cases p with
  | zero =>
    simp only [Nat.zero_dvd, Nat.mod_zero, natDist_eq_zero_iff]
  | succ p' =>
    let p := p' + 1
    have hp : 0 < p := Nat.succ_pos p'
    have haux : ∀ x y, x ≤ y → (p ∣ y - x ↔ x % p = y % p) := by
      intro x y hxy
      constructor
      · rintro ⟨k, hk⟩
        have hy : y = x + p * k := by omega
        rw [hy, Nat.add_mul_mod_self_left]
      · intro hmod
        have hx := (Nat.div_add_mod x p).symm
        have hy := (Nat.div_add_mod y p).symm
        have hdiv_le : x / p ≤ y / p := Nat.div_le_div_right hxy
        refine ⟨y / p - x / p, ?_⟩
        rw [Nat.mul_sub_left_distrib]
        omega
    unfold natDist
    split
    · next h => exact haux a b h
    · next h =>
      have hba : b ≤ a := Nat.le_of_lt (Nat.not_le.mp h)
      rw [haux b a hba, eq_comm]

/-- Bit-length parameter `L(n, d) = n * ⌈log₂(d + 1)⌉`. -/
def L (n d : Nat) : Nat :=
  n * bitWidth d

/-- Universal prime count `K = C(r, 2) * L(n, d) + 1` for separating up to `r` monomials. -/
def primeCount (n d r : Nat) : Nat :=
  (r * (r - 1) / 2) * L n d + 1

/-- Universal prime count `K = m * C(r, 2) * L(n, d) + 1` for simultaneously separating
    a family of up to `m` monomial lists, each of size at most `r`. -/
def familyPrimeCount (m n d r : Nat) : Nat :=
  m * (r * (r - 1) / 2) * L n d + 1

/-- Nonzero pairwise Kronecker distances over unordered pairs `{a, b}` from `A`. -/
def pairDists (n d : Nat) : List (Fin n → Nat) → List Nat
  | [] => []
  | a :: rest =>
    (rest.filterMap fun b =>
      let dist := natDist (kroneckerEncode n d a) (kroneckerEncode n d b)
      if dist = 0 then none else some dist) ++ pairDists n d rest

private theorem choose2_succ (k : Nat) :
    k + k * (k - 1) / 2 = (k + 1) * k / 2 := by
  have heven : 2 ∣ k * (k - 1) := by
    by_cases hmod : k % 2 = 0
    · refine ⟨(k / 2) * (k - 1), ?_⟩
      have hk : k = 2 * (k / 2) := by omega
      calc
        k * (k - 1) = (2 * (k / 2)) * (k - 1) := by rw [← hk]
        _ = 2 * ((k / 2) * (k - 1)) := Nat.mul_assoc _ _ _
    · refine ⟨k * (k / 2), ?_⟩
      have hk1 : k - 1 = 2 * (k / 2) := by omega
      calc
        k * (k - 1) = k * (2 * (k / 2)) := by rw [hk1]
        _ = 2 * (k * (k / 2)) := Nat.mul_left_comm _ _ _
  rcases heven with ⟨q, hq⟩
  have h1 : k * (k - 1) / 2 = q := by
    rw [hq, Nat.mul_div_cancel_left q (by decide : 0 < 2)]
  have h2 : (k + 1) * k = 2 * (k + q) := by
    cases k with
    | zero => simp at hq; omega
    | succ k' =>
      have hsub : k' + 1 - 1 = k' := by omega
      rw [hsub] at hq
      calc
        (k' + 1 + 1) * (k' + 1)
            = (k' + 1) * (k' + 1) + 1 * (k' + 1) := Nat.add_mul (k' + 1) 1 (k' + 1)
        _ = (k' + 1) * k' + (k' + 1) * 1 + (k' + 1) := by rw [Nat.mul_add, Nat.one_mul]
        _ = 2 * q + (k' + 1) + (k' + 1) := by rw [hq, Nat.mul_one]
        _ = 2 * ((k' + 1) + q) := by omega
  rw [h1, h2, Nat.mul_div_cancel_left (k + q) (by decide : 0 < 2)]

private theorem choose2_mono {a b : Nat} (h : a ≤ b) :
    a * (a - 1) / 2 ≤ b * (b - 1) / 2 :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))

private theorem length_filterMap_le {α β : Type} (f : α → Option β) (l : List α) :
    (l.filterMap f).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filterMap_cons, List.length_cons]
    cases hfa : f a with
    | none => simp only; omega
    | some _ => simp only [List.length_cons]; omega

theorem pairDists_length_le (n d : Nat) (A : List (Fin n → Nat)) :
    (pairDists n d A).length ≤ A.length * (A.length - 1) / 2 := by
  induction A with
  | nil => simp [pairDists]
  | cons a rest ih =>
    simp only [pairDists, List.length_append, List.length_cons, Nat.add_sub_cancel]
    have hfm := length_filterMap_le
      (fun b =>
        if natDist (kroneckerEncode n d a) (kroneckerEncode n d b) = 0 then none
        else some (natDist (kroneckerEncode n d a) (kroneckerEncode n d b)))
      rest
    have hstep := choose2_succ rest.length
    omega

theorem pairDists_pos (n d : Nat) (A : List (Fin n → Nat)) :
    ∀ x ∈ pairDists n d A, 1 ≤ x := by
  induction A with
  | nil => intro x hx; simp [pairDists] at hx
  | cons a rest ih =>
    intro x hx
    simp only [pairDists, List.mem_append, List.mem_filterMap] at hx
    rcases hx with ⟨b, _, hb⟩ | hx'
    · split at hb
      · cases hb
      · next hne =>
        injection hb with hxeq
        subst hxeq
        omega
    · exact ih x hx'

theorem pairDists_lt (n d : Nat) (A : List (Fin n → Nat))
    (hdeg : ∀ a ∈ A, ∀ i, a i ≤ d) :
    ∀ x ∈ pairDists n d A, x < 2 ^ L n d := by
  induction A with
  | nil => intro x hx; simp [pairDists] at hx
  | cons a rest ih =>
    intro x hx
    simp only [pairDists, List.mem_append, List.mem_filterMap] at hx
    rcases hx with ⟨b, hb_mem, hb⟩ | hx'
    · split at hb
      · cases hb
      · injection hb with hxeq
        subst hxeq
        exact natDist_lt_of_lt
          (kroneckerEncode_lt_two_pow n d a (hdeg a (List.mem_cons_self ..)))
          (kroneckerEncode_lt_two_pow n d b (hdeg b (List.mem_cons_of_mem a hb_mem)))
    · exact ih (fun c hc => hdeg c (List.mem_cons_of_mem a hc)) x hx'

theorem mem_pairDists_of_ne (n d : Nat) (A : List (Fin n → Nat))
    (hdeg : ∀ x ∈ A, ∀ i, x i ≤ d)
    {a b : Fin n → Nat} (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) :
    natDist (kroneckerEncode n d a) (kroneckerEncode n d b) ∈ pairDists n d A := by
  induction A with
  | nil => exact absurd ha List.not_mem_nil
  | cons c rest ih =>
    simp only [pairDists, List.mem_append, List.mem_filterMap]
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hne
      · left
        refine ⟨b, hb', ?_⟩
        have hdist_ne : natDist (kroneckerEncode n d a) (kroneckerEncode n d b) ≠ 0 := by
          intro hz
          have heq := (natDist_eq_zero_iff _ _).mp hz
          exact hne (kroneckerEncode_injective n d a b
            (hdeg a (List.mem_cons_self ..)) (hdeg b (List.mem_cons_of_mem a hb')) heq)
        simp [hdist_ne]
    · rcases List.mem_cons.mp hb with rfl | hb'
      · left
        refine ⟨a, ha', ?_⟩
        rw [natDist_comm]
        have hdist_ne : natDist (kroneckerEncode n d a) (kroneckerEncode n d b) ≠ 0 := by
          intro hz
          have heq := (natDist_eq_zero_iff _ _).mp hz
          exact hne (kroneckerEncode_injective n d a b
            (hdeg a (List.mem_cons_of_mem b ha')) (hdeg b (List.mem_cons_self ..)) heq)
        simp [hdist_ne]
      · right
        exact ih (fun x hx => hdeg x (List.mem_cons_of_mem c hx)) ha' hb'

private theorem list_prod_pos (xs : List Nat) (h : ∀ x ∈ xs, 1 ≤ x) : 1 ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (h x (List.mem_cons_self ..))
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

private theorem list_prod_le_pow (xs : List Nat) (B : Nat) (h : ∀ x ∈ xs, x ≤ B) :
    xs.prod ≤ B ^ xs.length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rw [List.prod_cons, List.length_cons, Nat.pow_succ, Nat.mul_comm (B ^ rest.length) B]
    exact Nat.mul_le_mul (h x (List.mem_cons_self ..))
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

private theorem list_dvd_prod_of_mem {x : Nat} {xs : List Nat} (hx : x ∈ xs) : x ∣ xs.prod := by
  induction xs with
  | nil => exact absurd hx List.not_mem_nil
  | cons a rest ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Nat.dvd_mul_right x rest.prod
    · exact Nat.dvd_trans (ih hx') (Nat.dvd_mul_left rest.prod a)

/-- Constructive pigeonhole helper: if `ps` is a list of primes and it is not the case that
    every `p ∈ ps` divides `M`, then some `p ∈ ps` does not divide `M`. -/
private theorem exists_mem_not_dvd (ps : List Nat) (M : Nat)
    (h : ¬ ∀ p ∈ ps, p ∣ M) : ∃ p ∈ ps, ¬ (p ∣ M) := by
  induction ps with
  | nil =>
    exfalso
    exact h (fun _ hp => absurd hp List.not_mem_nil)
  | cons p rest ih =>
    by_cases hdvd : p ∣ M
    · have hrest : ¬ ∀ q ∈ rest, q ∣ M := by
        intro hall
        apply h
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hdvd
        · exact hall q hq'
      rcases ih hrest with ⟨q, hq_mem, hq_ndvd⟩
      exact ⟨q, List.mem_cons_of_mem p hq_mem, hq_ndvd⟩
    · exact ⟨p, List.mem_cons_self .., hdvd⟩

/-- Pigeonhole principle on `firstPrimes`: for any `1 ≤ M ≤ 2 ^ k`, at least one of the
    first `k + 1` primes does not divide `M`. -/
theorem exists_prime_not_dvd_of_le (M k : Nat) (hM : 1 ≤ M) (hle : M ≤ 2 ^ k) :
    ∃ p ∈ firstPrimes (k + 1), ¬ (p ∣ M) := by
  apply exists_mem_not_dvd
  intro hall
  have hcard := card_prime_divisors_le M k (firstPrimes (k + 1)) hM hle
    (firstPrimes_nodup (k + 1))
    (fun p hp => ⟨firstPrimes_all_prime (k + 1) p hp, hall p hp⟩)
  rw [firstPrimes_length] at hcard
  omega

/-- **Simultaneous Family Separation Theorem (T06 / T17 / T19a)**:
    Given a family `As` of at most `m` exponent-vector lists, each of length at most `r`
    with coordinate degrees at most `d`, there exists a SINGLE prime
    `p ∈ firstPrimes (familyPrimeCount m n d r)` that separates all distinct pairs
    within EVERY list `A ∈ As` simultaneously. -/
theorem exists_separating_prime_family (m n d r : Nat) (As : List (List (Fin n → Nat)))
    (hm : As.length ≤ m)
    (hcard : ∀ A ∈ As, A.length ≤ r)
    (hdeg : ∀ A ∈ As, ∀ a ∈ A, ∀ i, a i ≤ d) :
    ∃ p ∈ firstPrimes (familyPrimeCount m n d r),
      ∀ A ∈ As, ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
        kroneckerEncode n d a % p ≠ kroneckerEncode n d b % p := by
  let ds : List Nat := (As.map (pairDists n d)).flatten
  let M : Nat := ds.prod
  have hds_pos : ∀ x ∈ ds, 1 ≤ x := by
    intro x hx
    rw [List.mem_flatten] at hx
    rcases hx with ⟨l, hl, hxl⟩
    rw [List.mem_map] at hl
    rcases hl with ⟨A, _, rfl⟩
    exact pairDists_pos n d A x hxl
  have hds_le : ∀ x ∈ ds, x ≤ 2 ^ L n d := by
    intro x hx
    rw [List.mem_flatten] at hx
    rcases hx with ⟨l, hl, hxl⟩
    rw [List.mem_map] at hl
    rcases hl with ⟨A, hA, rfl⟩
    exact Nat.le_of_lt (pairDists_lt n d A (hdeg A hA) x hxl)
  have hds_len : ds.length ≤ m * (r * (r - 1) / 2) := by
    have hflat_bound : ∀ (ls : List (List (Fin n → Nat))),
        (∀ A ∈ ls, A.length ≤ r) →
        ((ls.map (pairDists n d)).flatten).length ≤ ls.length * (r * (r - 1) / 2) := by
      intro ls hls
      induction ls with
      | nil => simp
      | cons A rest ih =>
        simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
        have hA := Nat.le_trans (pairDists_length_le n d A)
          (choose2_mono (hls A (List.mem_cons_self ..)))
        have hrest := ih (fun B hB => hls B (List.mem_cons_of_mem A hB))
        rw [Nat.add_mul, Nat.one_mul]
        omega
    exact Nat.le_trans (hflat_bound As hcard) (Nat.mul_le_mul_right _ hm)
  have hM_pos : 1 ≤ M := list_prod_pos ds hds_pos
  have hM_le : M ≤ 2 ^ (m * (r * (r - 1) / 2) * L n d) := by
    calc
      M ≤ (2 ^ L n d) ^ ds.length := list_prod_le_pow ds (2 ^ L n d) hds_le
      _ = 2 ^ (L n d * ds.length) := (Nat.pow_mul 2 (L n d) ds.length).symm
      _ = 2 ^ (ds.length * L n d) := by rw [Nat.mul_comm]
      _ ≤ 2 ^ (m * (r * (r - 1) / 2) * L n d) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_right (L n d) hds_len)
  rcases exists_prime_not_dvd_of_le M (m * (r * (r - 1) / 2) * L n d) hM_pos hM_le with
    ⟨p, hp_mem, hp_ndvd⟩
  refine ⟨p, hp_mem, fun A hA a ha b hb hne hmod => ?_⟩
  have hdist_mem_A : natDist (kroneckerEncode n d a) (kroneckerEncode n d b) ∈ pairDists n d A :=
    mem_pairDists_of_ne n d A (hdeg A hA) ha hb hne
  have hdist_mem_ds : natDist (kroneckerEncode n d a) (kroneckerEncode n d b) ∈ ds :=
    List.mem_flatten.mpr ⟨pairDists n d A, List.mem_map.mpr ⟨A, hA, rfl⟩, hdist_mem_A⟩
  have hp_dvd_dist : p ∣ natDist (kroneckerEncode n d a) (kroneckerEncode n d b) :=
    (dvd_natDist_iff_mod_eq p _ _).mpr hmod
  exact hp_ndvd (Nat.dvd_trans hp_dvd_dist (list_dvd_prod_of_mem hdist_mem_ds))

/-- **Universal Prime List Separation Theorem (T06)**:
    For ANY list `A` of at most `r` exponent vectors in `{0, ..., d}^n`,
    there exists a prime `p ∈ firstPrimes (primeCount n d r)` (independent of `A`)
    such that `kroneckerEncode n d a % p ≠ kroneckerEncode n d b % p`
    for all distinct `a, b ∈ A`. -/
theorem exists_separating_prime (n d r : Nat) (A : List (Fin n → Nat))
    (hcard : A.length ≤ r) (hdeg : ∀ a ∈ A, ∀ i, a i ≤ d) :
    ∃ p ∈ firstPrimes (primeCount n d r),
      ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
        kroneckerEncode n d a % p ≠ kroneckerEncode n d b % p := by
  have hfam := exists_separating_prime_family 1 n d r [A]
    (Nat.le_refl 1)
    (fun B hB => by rcases List.mem_singleton.mp hB with rfl; exact hcard)
    (fun B hB => by rcases List.mem_singleton.mp hB with rfl; exact hdeg)
  have hcount : familyPrimeCount 1 n d r = primeCount n d r := by
    simp [familyPrimeCount, primeCount]
  rw [hcount] at hfam
  rcases hfam with ⟨p, hp_mem, hsep⟩
  exact ⟨p, hp_mem, hsep A (List.mem_singleton.mpr rfl)⟩

end VerifiedDifferentialTesting.Algebra
