/-!
# Kronecker Monomial Encoding and Bit-Width Bounds (Roadmap Task T04)

Implements the base-`(d + 1)` Kronecker encoding of multivariate monomial
exponent vectors `a : Fin n → Nat` with coordinate degree bound `a i ≤ d`:
  `kroneckerEncode n d a = ∑_{i=0}^{n-1} a i * (d + 1) ^ i`

Proves:
- Range bound: `kroneckerEncode n d a < (d + 1) ^ n`
- Injectivity and equivalence on `{0, ..., d}^n` (handling `d = 0` and `n = 0`)
- Modular congruence helper `kroneckerEncode_mod_eq` for T07 variable substitution
- Exact binary width `bitWidth d = ⌈log₂(d + 1)⌉` and its power/tightness bounds.
-/

namespace VerifiedDifferentialTesting.Algebra

/-- Finite sum over `Fin n`: `∑_{i=0}^{n-1} f i`. -/
def natFinSum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + natFinSum n (fun i => f i.succ)

@[simp]
theorem natFinSum_zero (f : Fin 0 → Nat) : natFinSum 0 f = 0 := rfl

@[simp]
theorem natFinSum_succ (n : Nat) (f : Fin (n + 1) → Nat) :
    natFinSum (n + 1) f = f ⟨0, Nat.zero_lt_succ n⟩ + natFinSum n (fun i => f i.succ) := rfl

theorem natFinSum_congr (n : Nat) (f g : Fin n → Nat) (h : ∀ i, f i = g i) :
    natFinSum n f = natFinSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [natFinSum_succ]
    rw [h ⟨0, Nat.zero_lt_succ n⟩, ih _ _ (fun i => h i.succ)]

theorem natFinSum_mul_left (n c : Nat) (f : Fin n → Nat) :
    natFinSum n (fun i => c * f i) = c * natFinSum n f := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [natFinSum_succ]
    rw [ih (fun i => f i.succ), Nat.mul_add]

theorem natFinSum_mod_congr (n p : Nat) (f g : Fin n → Nat) (h : ∀ i, f i % p = g i % p) :
    natFinSum n f % p = natFinSum n g % p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [natFinSum_succ]
    rw [Nat.add_mod, h ⟨0, Nat.zero_lt_succ n⟩, ih _ _ (fun i => h i.succ), ← Nat.add_mod]

/-- Base-`(d + 1)` Kronecker encoding of an exponent vector `a : Fin n → Nat`:
    `∑_{i=0}^{n-1} a i * (d + 1) ^ i`. -/
def kroneckerEncode (n d : Nat) (a : Fin n → Nat) : Nat :=
  natFinSum n (fun i => a i * (d + 1) ^ i.val)

@[simp]
theorem kroneckerEncode_zero (d : Nat) (a : Fin 0 → Nat) :
    kroneckerEncode 0 d a = 0 := rfl

/-- Horner recurrence for `kroneckerEncode`. -/
theorem kroneckerEncode_succ (n d : Nat) (a : Fin (n + 1) → Nat) :
    kroneckerEncode (n + 1) d a =
      a ⟨0, Nat.zero_lt_succ n⟩ + (d + 1) * kroneckerEncode n d (fun i => a i.succ) := by
  unfold kroneckerEncode
  rw [natFinSum_succ]
  simp only [Nat.pow_zero, Nat.mul_one]
  congr 1
  rw [← natFinSum_mul_left]
  apply natFinSum_congr
  intro i
  simp only [Fin.val_succ, Nat.pow_succ]
  rw [Nat.mul_comm ((d + 1) ^ i.val) (d + 1), ← Nat.mul_assoc, Nat.mul_comm (a i.succ) (d + 1),
    Nat.mul_assoc]

/-- Range bound (T04): if every coordinate satisfies `a i ≤ d`, then
    `kroneckerEncode n d a < (d + 1) ^ n`. Works uniformly for `d = 0` and `n = 0`. -/
theorem kroneckerEncode_lt (n d : Nat) (a : Fin n → Nat) (ha : ∀ i, a i ≤ d) :
    kroneckerEncode n d a < (d + 1) ^ n := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [kroneckerEncode_succ, Nat.pow_succ, Nat.mul_comm ((d + 1) ^ n) (d + 1)]
    have h0 : a ⟨0, Nat.zero_lt_succ n⟩ ≤ d := ha ⟨0, Nat.zero_lt_succ n⟩
    have htail : kroneckerEncode n d (fun i => a i.succ) < (d + 1) ^ n :=
      ih (fun i => a i.succ) (fun i => ha i.succ)
    have htail_le : kroneckerEncode n d (fun i => a i.succ) + 1 ≤ (d + 1) ^ n := htail
    have hmul : (d + 1) * (kroneckerEncode n d (fun i => a i.succ) + 1) ≤ (d + 1) * (d + 1) ^ n :=
      Nat.mul_le_mul_left (d + 1) htail_le
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega

/-- Injectivity of `kroneckerEncode` on `{0, ..., d}^n` (T04).
    Handles `d = 0` and `n = 0` seamlessly. -/
theorem kroneckerEncode_injective (n d : Nat) (a b : Fin n → Nat)
    (ha : ∀ i, a i ≤ d) (hb : ∀ i, b i ≤ d)
    (heq : kroneckerEncode n d a = kroneckerEncode n d b) : a = b := by
  induction n with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [kroneckerEncode_succ, kroneckerEncode_succ] at heq
    have hpos : 0 < d + 1 := Nat.succ_pos d
    have ha0 : a ⟨0, Nat.zero_lt_succ n⟩ < d + 1 := Nat.lt_succ_of_le (ha ⟨0, Nat.zero_lt_succ n⟩)
    have hb0 : b ⟨0, Nat.zero_lt_succ n⟩ < d + 1 := Nat.lt_succ_of_le (hb ⟨0, Nat.zero_lt_succ n⟩)
    have hhead : a ⟨0, Nat.zero_lt_succ n⟩ = b ⟨0, Nat.zero_lt_succ n⟩ := by
      have hmod := congrArg (· % (d + 1)) heq
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha0, Nat.mod_eq_of_lt hb0] at hmod
      exact hmod
    have htail_eq :
        kroneckerEncode n d (fun i => a i.succ) = kroneckerEncode n d (fun i => b i.succ) := by
      have hdiv := congrArg (· / (d + 1)) heq
      simp only [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt ha0, Nat.div_eq_of_lt hb0,
        Nat.zero_add] at hdiv
      exact hdiv
    have htail : (fun i : Fin n => a i.succ) = (fun i : Fin n => b i.succ) :=
      ih (fun i => a i.succ) (fun i => b i.succ) (fun i => ha i.succ) (fun i => hb i.succ) htail_eq
    funext i
    cases i using Fin.cases with
    | zero => exact hhead
    | succ j => exact congrFun htail j

/-- Equivalence of Kronecker encodings on `{0, ..., d}^n` (T04). -/
theorem kroneckerEncode_eq_iff (n d : Nat) (a b : Fin n → Nat)
    (ha : ∀ i, a i ≤ d) (hb : ∀ i, b i ≤ d) :
    kroneckerEncode n d a = kroneckerEncode n d b ↔ a = b :=
  ⟨kroneckerEncode_injective n d a b ha hb, fun h => h ▸ rfl⟩

/-- Modular congruence helper for T07:
    reducing each weight `(d + 1)^i` modulo `p` preserves `kroneckerEncode n d a % p`. -/
theorem kroneckerEncode_mod_eq (n d p : Nat) (a : Fin n → Nat) :
    kroneckerEncode n d a % p =
      natFinSum n (fun i => a i * ((d + 1) ^ i.val % p)) % p := by
  unfold kroneckerEncode
  apply natFinSum_mod_congr
  intro i
  rw [Nat.mul_mod, Nat.mul_mod (a i) ((d + 1) ^ i.val % p), Nat.mod_mod]

/-- Exact bit-width `⌈log₂(d + 1)⌉`: the number of binary digits of `d`.
    Satisfies `bitWidth 0 = 0`, `bitWidth 1 = 1`, `bitWidth 2 = 2`, `bitWidth 3 = 2`, etc. -/
def bitWidth : Nat → Nat
  | 0 => 0
  | d + 1 => 1 + bitWidth ((d + 1) / 2)

@[simp]
theorem bitWidth_zero : bitWidth 0 = 0 := by
  rw [bitWidth]

theorem bitWidth_succ (d : Nat) : bitWidth (d + 1) = 1 + bitWidth ((d + 1) / 2) := by
  rw [bitWidth]

/-- `bitWidth d = 0` iff `d = 0`. -/
theorem bitWidth_eq_zero_iff (d : Nat) : bitWidth d = 0 ↔ d = 0 := by
  cases d with
  | zero => simp
  | succ d =>
    rw [bitWidth_succ]
    omega

/-- Upper power bound: `d + 1 ≤ 2 ^ bitWidth d`. -/
theorem succ_le_two_pow_bitWidth (d : Nat) : d + 1 ≤ 2 ^ bitWidth d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    cases d with
    | zero => simp
    | succ d =>
      rw [bitWidth_succ, Nat.pow_add, Nat.pow_one]
      have hlt : (d + 1) / 2 < d + 1 := Nat.div_lt_self (Nat.succ_pos d) (by omega)
      have hih := ih ((d + 1) / 2) hlt
      omega

/-- Power bound for the Kronecker range: `(d + 1) ^ n ≤ 2 ^ (n * bitWidth d)`. -/
theorem pow_succ_le_two_pow_mul_bitWidth (n d : Nat) :
    (d + 1) ^ n ≤ 2 ^ (n * bitWidth d) := by
  rw [Nat.mul_comm, Nat.pow_mul]
  exact Nat.pow_le_pow_left (succ_le_two_pow_bitWidth d) n

/-- Strict binary range bound on `kroneckerEncode`:
    `kroneckerEncode n d a < 2 ^ (n * bitWidth d)`. -/
theorem kroneckerEncode_lt_two_pow (n d : Nat) (a : Fin n → Nat) (ha : ∀ i, a i ≤ d) :
    kroneckerEncode n d a < 2 ^ (n * bitWidth d) :=
  Nat.lt_of_lt_of_le (kroneckerEncode_lt n d a ha) (pow_succ_le_two_pow_mul_bitWidth n d)

/-- Linear upper bound: `bitWidth d ≤ d`. -/
theorem bitWidth_le (d : Nat) : bitWidth d ≤ d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    cases d with
    | zero => simp
    | succ d =>
      rw [bitWidth_succ]
      have hlt : (d + 1) / 2 < d + 1 := Nat.div_lt_self (Nat.succ_pos d) (by omega)
      have hih := ih ((d + 1) / 2) hlt
      omega

/-- Tightness of `bitWidth d = ⌈log₂(d + 1)⌉`:
    for every `d ≥ 1`, `2 ^ (bitWidth d - 1) < d + 1`. -/
theorem two_pow_bitWidth_sub_one_lt (d : Nat) (hd : 1 ≤ d) :
    2 ^ (bitWidth d - 1) < d + 1 := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [bitWidth_succ]
      have hsub : 1 + bitWidth ((d + 1) / 2) - 1 = bitWidth ((d + 1) / 2) := by omega
      rw [hsub]
      by_cases hdiv : (d + 1) / 2 = 0
      · rw [hdiv, bitWidth_zero, Nat.pow_zero]
        omega
      · have hpos : 1 ≤ (d + 1) / 2 := Nat.pos_of_ne_zero hdiv
        have hlt : (d + 1) / 2 < d + 1 := Nat.div_lt_self (Nat.succ_pos d) (by omega)
        have hih := ih ((d + 1) / 2) hlt hpos
        have hbw_pos : 1 ≤ bitWidth ((d + 1) / 2) := by
          have hne : bitWidth ((d + 1) / 2) ≠ 0 := by
            intro hz
            exact hdiv ((bitWidth_eq_zero_iff _).mp hz)
          omega
        have hpow : 2 ^ bitWidth ((d + 1) / 2) = 2 * 2 ^ (bitWidth ((d + 1) / 2) - 1) := by
          calc
            2 ^ bitWidth ((d + 1) / 2)
                = 2 ^ (bitWidth ((d + 1) / 2) - 1 + 1) := by rw [Nat.sub_add_cancel hbw_pos]
            _ = 2 ^ (bitWidth ((d + 1) / 2) - 1) * 2 := Nat.pow_succ _ _
            _ = 2 * 2 ^ (bitWidth ((d + 1) / 2) - 1) := Nat.mul_comm _ _
        rw [hpow]
        omega

/-- Monotonicity of `bitWidth`. -/
theorem bitWidth_mono {d₁ d₂ : Nat} (h : d₁ ≤ d₂) : bitWidth d₁ ≤ bitWidth d₂ := by
  induction d₁ using Nat.strongRecOn generalizing d₂ with
  | ind d₁ ih =>
    cases d₁ with
    | zero => simp
    | succ d₁ =>
      cases d₂ with
      | zero => omega
      | succ d₂ =>
        rw [bitWidth_succ, bitWidth_succ]
        have hlt : (d₁ + 1) / 2 < d₁ + 1 := Nat.div_lt_self (Nat.succ_pos d₁) (by omega)
        have hdiv : (d₁ + 1) / 2 ≤ (d₂ + 1) / 2 := Nat.div_le_div_right h
        have hih := ih ((d₁ + 1) / 2) hlt hdiv
        omega

end VerifiedDifferentialTesting.Algebra
