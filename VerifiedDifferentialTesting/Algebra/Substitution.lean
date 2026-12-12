import VerifiedDifferentialTesting.Algebra.PolyCore
import VerifiedDifferentialTesting.Algebra.Kronecker
import VerifiedDifferentialTesting.Algebra.PrimeSeparation

/-!
# Variable Substitution Homomorphism and Collision-Free Non-Zero Preservation (Roadmap Task T07)

Implements the Klivans–Spielman / Kronecker modular substitution
`x_i ↦ t ^ ((d + 1)^i mod p)` mapping an `n`-variate polynomial `D : MvPoly n`
to a sparse univariate polynomial `substPoly d p D : UniPoly`.

Proves:
1. Modular congruence (`substExp_mod_eq`): `substExp d p m % p = kroneckerEncode n d m.get % p`.
2. Evaluation correspondence (`monomial_eval_substPoint`, `eval_substPoly`):
   `(substPoly d p D).eval t = D.eval (substPoint n d p t)`.
3. Collision-free injectivity (`substExp_inj_of_collision_free`) and non-zero preservation
   (`substPoly_ne_zero_of_collision_free`, `exists_prime_substPoly_ne_zero`).
4. Sparsity preservation (`substPoly_sparsity_le`) and exponent/degree bounds
   (`substExp_le`, `substPoly_support_le`, `substPoly_natDegree_le`).

Zero external dependencies: pure Lean 4.36.0.
-/

namespace VerifiedDifferentialTesting.Algebra

/-! ## Section 1: Elementary helper lemmas -/

private theorem rat_pow_mul_local (a : Rat) (m n : Nat) :
    a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => simp [Rat.pow_zero]
  | succ n ih =>
    rw [Nat.mul_succ, rat_pow_add, ih, Rat.pow_succ]

private theorem rat_prod_finRange_pow (n : Nat) (t : Rat) (f : Fin n → Nat) :
    ((List.finRange n).map (fun i => t ^ f i)).prod = t ^ natFinSum n f := by
  induction n with
  | zero =>
    simp [Rat.pow_zero]
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    simp only [natFinSum_succ, rat_pow_add]
    congr 1
    exact ih (fun i => f i.succ)

private theorem natFinSum_le_mul (n B : Nat) (f : Fin n → Nat) (hf : ∀ i, f i ≤ B) :
    natFinSum n f ≤ n * B := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [natFinSum_succ, Nat.succ_mul]
    have h0 : f ⟨0, Nat.zero_lt_succ n⟩ ≤ B := hf ⟨0, Nat.zero_lt_succ n⟩
    have htail : natFinSum n (fun i => f i.succ) ≤ n * B := ih (fun i => f i.succ) (fun i => hf i.succ)
    omega

private theorem ofTermsList_length_le {K : Type} [SparseAssoc.KeyOrder K] (ts : List (K × Rat)) :
    (SparseAssoc.ofTermsList ts).length ≤ ts.length := by
  induction ts with
  | nil => simp [SparseAssoc.ofTermsList]
  | cons p rest ih =>
    rcases p with ⟨k, c⟩
    simp only [SparseAssoc.ofTermsList, List.length_cons]
    have hmerge := SparseAssoc.length_mergeAdd_le (SparseAssoc.singleton k c) (SparseAssoc.ofTermsList rest)
    have hsing : (SparseAssoc.singleton k c).length ≤ 1 := by
      unfold SparseAssoc.singleton
      split <;> simp
    omega

private theorem ofTermsList_support_subset {K : Type} [SparseAssoc.KeyOrder K] (ts : List (K × Rat)) :
    ∀ k ∈ (SparseAssoc.ofTermsList ts).map Prod.fst, k ∈ ts.map Prod.fst := by
  induction ts with
  | nil => intro _ h; cases h
  | cons p rest ih =>
    rcases p with ⟨k', c⟩
    intro k hk
    simp only [SparseAssoc.ofTermsList] at hk
    rcases SparseAssoc.support_mergeAdd_subset _ _ k hk with h1 | h2
    · unfold SparseAssoc.singleton at h1
      split at h1
      · cases h1
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h1
        subst h1
        simp
    · exact List.mem_cons_of_mem k' (ih k h2)

/-! ## Section 2: Substitution definitions (T07) -/

/-- Modular Kronecker weight `w_i = (d + 1)^i mod p` for variable `i : Fin n`. (T07) -/
def weight {n : Nat} (d p : Nat) (i : Fin n) : Nat :=
  (d + 1) ^ i.val % p

/-- Substituted univariate exponent `∑_{i=0}^{n-1} m_i * ((d + 1)^i mod p)` for monomial `m`. (T07) -/
def substExp {n : Nat} (d p : Nat) (m : Monomial n) : Nat :=
  natFinSum n (fun i => m.get i * weight d p i)

/-- Univariate curve point `i ↦ t ^ weight d p i` in `Rat^n`. (T07) -/
def substPoint (n d p : Nat) (t : Rat) : Fin n → Rat :=
  fun i => t ^ weight d p i

/-- Substituted univariate polynomial `D(t^{w_0}, ..., t^{w_{n-1}})` in canonical `UniPoly` form. (T07) -/
def substPoly {n : Nat} (d p : Nat) (D : MvPoly n) : UniPoly :=
  UniPoly.ofTerms (D.terms.map (fun (m, c) => (substExp d p m, c)))

/-! ## Section 3: Modular congruence and evaluation correspondence (T07) -/

/-- **Modular congruence (T07)**:
`substExp d p m` is congruent modulo `p` to the Kronecker encoding `kroneckerEncode n d m.get`. -/
theorem substExp_mod_eq {n : Nat} (d p : Nat) (m : Monomial n) :
    substExp d p m % p = kroneckerEncode n d m.get % p :=
  (kroneckerEncode_mod_eq n d p m.get).symm

/-- **Monomial evaluation correspondence (T07)**:
evaluating monomial `m` at `substPoint n d p t` yields `t ^ substExp d p m`. -/
theorem monomial_eval_substPoint {n : Nat} (d p : Nat) (m : Monomial n) (t : Rat) :
    m.eval (substPoint n d p t) = t ^ substExp d p m := by
  unfold Monomial.eval substPoint substExp
  calc
    ((List.finRange n).map (fun i => (t ^ weight d p i) ^ m.get i)).prod
        = ((List.finRange n).map (fun i => t ^ (m.get i * weight d p i))).prod := by
          congr 1
          apply List.map_congr_left
          intro i _
          rw [← rat_pow_mul_local, Nat.mul_comm]
    _ = t ^ natFinSum n (fun i => m.get i * weight d p i) :=
          rat_prod_finRange_pow n t (fun i => m.get i * weight d p i)

/-- **Polynomial evaluation correspondence (T07)**:
evaluating `substPoly d p D` at `t` equals evaluating `D` at `substPoint n d p t`. -/
theorem eval_substPoly {n : Nat} (d p : Nat) (D : MvPoly n) (t : Rat) :
    (substPoly d p D).eval t = D.eval (substPoint n d p t) := by
  unfold substPoly
  rw [UniPoly.eval_ofTerms, MvPoly.eval_eq_sum, List.map_map]
  apply rat_sum_map_congr
  intro q _
  rcases q with ⟨m, c⟩
  simp only [Function.comp_def]
  rw [monomial_eval_substPoint]

/-! ## Section 4: Collision-freeness and non-zero preservation (T07) -/

/-- **Collision-free implies injective on support (T07)**:
if `kroneckerEncode · % p` separates all distinct monomials in `D.support`, then
`substExp d p` is injective on `D.support`. -/
theorem substExp_inj_of_collision_free {n : Nat} (d p : Nat) (D : MvPoly n)
    (hcf : ∀ m₁ ∈ D.support, ∀ m₂ ∈ D.support, m₁ ≠ m₂ →
      kroneckerEncode n d m₁.get % p ≠ kroneckerEncode n d m₂.get % p) :
    ∀ m₁ ∈ D.support, ∀ m₂ ∈ D.support, m₁ ≠ m₂ →
      substExp d p m₁ ≠ substExp d p m₂ := by
  intro m₁ hm₁ m₂ hm₂ hne heq
  apply hcf m₁ hm₁ m₂ hm₂ hne
  rw [← substExp_mod_eq d p m₁, ← substExp_mod_eq d p m₂, heq]

/-- Under collision-freeness on `D.support`, every monomial `m ∈ D.support` retains its exact
coefficient at exponent `substExp d p m` in `substPoly d p D`. (T07) -/
theorem coeff_substPoly_of_collision_free {n : Nat} (d p : Nat) (D : MvPoly n)
    (hcf : ∀ m₁ ∈ D.support, ∀ m₂ ∈ D.support, m₁ ≠ m₂ →
      kroneckerEncode n d m₁.get % p ≠ kroneckerEncode n d m₂.get % p)
    {m : Monomial n} (hm : m ∈ D.support) :
    (substPoly d p D).coeff (substExp d p m) = D.coeff m := by
  have hinj := substExp_inj_of_collision_free d p D hcf
  rcases List.mem_map.mp hm with ⟨⟨m', c⟩, hmem, hm'⟩
  simp only at hm'
  subst hm'
  have hDcoeff : D.coeff m' = c := SparseAssoc.lookup_mem_of_sorted D.sorted hmem
  rw [hDcoeff]
  unfold substPoly
  rw [UniPoly.coeff_ofTerms, List.map_map]
  have hsingle := rat_sum_map_eq_single D.terms
    (fun q => if substExp d p q.1 = substExp d p m' then q.2 else 0)
    (m', c) (SparseAssoc.nodup_of_sorted D.sorted) hmem (by
      intro q hq hqne
      have hq1_ne : q.1 ≠ m' := by
        intro h1
        rcases q with ⟨qm, qc⟩
        simp only at h1
        subst h1
        have hql := SparseAssoc.lookup_mem_of_sorted D.sorted hq
        have hceq : qc = c := hql.symm.trans hDcoeff
        subst hceq
        exact hqne rfl
      have hq1_mem : q.1 ∈ D.support := List.mem_map.mpr ⟨q, hq, rfl⟩
      have hexp_ne : substExp d p q.1 ≠ substExp d p m' := hinj q.1 hq1_mem m' hm hq1_ne
      simp [hexp_ne])
  simpa [Function.comp_def] using hsingle

/-- **Non-zero preservation (T07 core)**:
if `D ≠ 0` and `p` separates all pairs of distinct monomials in `D.support` modulo `p`,
then `substPoly d p D ≠ 0`. -/
theorem substPoly_ne_zero_of_collision_free {n : Nat} (d p : Nat) (D : MvPoly n)
    (hD : D ≠ 0)
    (hcf : ∀ m₁ ∈ D.support, ∀ m₂ ∈ D.support, m₁ ≠ m₂ →
      kroneckerEncode n d m₁.get % p ≠ kroneckerEncode n d m₂.get % p) :
    substPoly d p D ≠ 0 := by
  have hterms_ne : D.terms ≠ [] := by
    intro hnil
    apply hD
    exact (MvPoly.sparsity_eq_zero_iff D).mp (by simp [MvPoly.sparsity, hnil])
  cases hterms : D.terms with
  | nil => exact absurd hterms hterms_ne
  | cons hd tl =>
    rcases hd with ⟨m₀, c₀⟩
    have hmem_terms : (m₀, c₀) ∈ D.terms := by rw [hterms]; exact List.mem_cons_self ..
    have hm₀ : m₀ ∈ D.support := List.mem_map.mpr ⟨(m₀, c₀), hmem_terms, rfl⟩
    have hc₀ : D.coeff m₀ ≠ 0 := (MvPoly.mem_support_iff D m₀).mp hm₀
    intro hzero
    have hcoeff := coeff_substPoly_of_collision_free d p D hcf hm₀
    rw [hzero, UniPoly.coeff_zero] at hcoeff
    exact hc₀ hcoeff.symm

/-- **Universal prime existence for non-zero substitution (T06 + T07)**:
for any nonzero `D : MvPoly n` with coordinate degrees `≤ d` and sparsity `≤ r`,
there exists a prime `p ∈ firstPrimes (primeCount n d r)` such that `substPoly d p D ≠ 0`. -/
theorem exists_prime_substPoly_ne_zero {n d r : Nat} (D : MvPoly n)
    (hD : D ≠ 0) (hdeg : D.degBounded d) (hsp : D.sparsity ≤ r) :
    ∃ p ∈ firstPrimes (primeCount n d r), substPoly d p D ≠ 0 := by
  let A : List (Fin n → Nat) := D.support.map Monomial.get
  have hcard : A.length ≤ r := by
    simpa [A, MvPoly.support, MvPoly.sparsity] using hsp
  have hdegA : ∀ a ∈ A, ∀ i, a i ≤ d := by
    intro a ha i
    rcases List.mem_map.mp ha with ⟨m, hm, rfl⟩
    exact hdeg m hm i
  rcases exists_separating_prime n d r A hcard hdegA with ⟨p, hp_mem, hsep⟩
  refine ⟨p, hp_mem, substPoly_ne_zero_of_collision_free d p D hD ?_⟩
  intro m₁ hm₁ m₂ hm₂ hne
  apply hsep m₁.get (List.mem_map.mpr ⟨m₁, hm₁, rfl⟩) m₂.get (List.mem_map.mpr ⟨m₂, hm₂, rfl⟩)
  intro hget
  exact hne (Monomial.ext (fun i => congrFun hget i))

/-! ## Section 5: Sparsity and exponent/degree bounds (T07) -/

/-- **Sparsity bound (T07)**: substitution never increases sparsity. -/
theorem substPoly_sparsity_le {n : Nat} (d p : Nat) (D : MvPoly n) :
    (substPoly d p D).sparsity ≤ D.sparsity := by
  unfold substPoly UniPoly.sparsity UniPoly.ofTerms MvPoly.sparsity
  calc
    (SparseAssoc.ofTermsList (D.terms.map (fun (m, c) => (substExp d p m, c)))).length
        ≤ (D.terms.map (fun (m, c) => (substExp d p m, c))).length := ofTermsList_length_le _
    _ = D.terms.length := List.length_map _

/-- **Exponent bound (T07)**: for `p ≥ 1` and coordinate degrees `≤ d`,
`substExp d p m ≤ n * d * (p - 1)`. -/
theorem substExp_le {n : Nat} (d p : Nat) (hp : 1 ≤ p) (m : Monomial n)
    (hm : ∀ i, m.get i ≤ d) :
    substExp d p m ≤ n * d * (p - 1) := by
  unfold substExp
  have hterm : ∀ i : Fin n, m.get i * weight d p i ≤ d * (p - 1) := by
    intro i
    have hw : weight d p i ≤ p - 1 := by
      have hlt : (d + 1) ^ i.val % p < p := Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) hp)
      unfold weight
      omega
    exact Nat.mul_le_mul (hm i) hw
  have hsum := natFinSum_le_mul n (d * (p - 1)) (fun i => m.get i * weight d p i) hterm
  rwa [← Nat.mul_assoc] at hsum

/-- **Support degree bound (T07)**: every exponent in `(substPoly d p D).support`
is at most `n * d * (p - 1)`. -/
theorem substPoly_support_le {n : Nat} (d p : Nat) (hp : 1 ≤ p) (D : MvPoly n)
    (hdeg : D.degBounded d) :
    ∀ e ∈ (substPoly d p D).support, e ≤ n * d * (p - 1) := by
  intro e he
  unfold substPoly UniPoly.support UniPoly.ofTerms at he
  have hmem := ofTermsList_support_subset _ e he
  rw [List.map_map] at hmem
  rcases List.mem_map.mp hmem with ⟨⟨m, c⟩, hm_terms, rfl⟩
  have hm_sup : m ∈ D.support := List.mem_map.mpr ⟨(m, c), hm_terms, rfl⟩
  exact substExp_le d p hp m (hdeg m hm_sup)

/-- **Degree bound corollary (T07)**: `(substPoly d p D).natDegree ≤ n * d * (p - 1)`. -/
theorem substPoly_natDegree_le {n : Nat} (d p : Nat) (hp : 1 ≤ p) (D : MvPoly n)
    (hdeg : D.degBounded d) :
    (substPoly d p D).natDegree ≤ n * d * (p - 1) :=
  UniPoly.natDegree_le_of_forall_mem_support (substPoly_support_le d p hp D hdeg)

end VerifiedDifferentialTesting.Algebra
