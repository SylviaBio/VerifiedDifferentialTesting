import VerifiedDifferentialTesting.Algebra.PolyCore
import VerifiedDifferentialTesting.Algebra.Sparsity
import VerifiedDifferentialTesting.Algebra.Vandermonde
import VerifiedDifferentialTesting.Algebra.LinearNullspace
import VerifiedDifferentialTesting.Semantics.Syntax
import VerifiedDifferentialTesting.Semantics.Evaluation
import VerifiedDifferentialTesting.Semantics.PolynomialSemantics
import VerifiedDifferentialTesting.Semantics.Equivalence

/-!
# Universal Hitting Set Lower Bound (Roadmap Task T12 / P3.3)

Proves the information-theoretic lower bound for black-box differential testing of
`(d, s)`-bounded-sparse arithmetic programs over `Rat^n`:

Any fixed finite test set `H : List (Fin n → Rat)` that is complete for all pairs of
`(d, s)`-bounded-sparse programs `P, Q : Program n` must have cardinality
`|H| ≥ min(2s, (d + 1)^n)`.

Proof outline:
1. Enumerate all `(d + 1)^n` distinct monomials in `{0, ..., d}^n` (`allBoundedMonomials n d`)
   and prove length `(d + 1)^n`, pairwise distinctness (`Nodup`), and degree bound `≤ d`.
2. Take the first `q = min(2s, (d + 1)^n)` distinct monomials. Whenever `H.length < q`,
   apply exact rational Gaussian elimination (`Algebra.exists_nonzero_kernel_vec_list`)
   to the `|H| × q` evaluation matrix `M_{x, j} = mon_j(x)` to obtain a nonzero linear
   combination `D = ∑_j c_j * mon_j ≠ 0` that vanishes on every `x ∈ H`, has
   `D.degBounded d`, and satisfies `D.sparsity ≤ q ≤ 2 * s`.
3. Split `D.terms` into `firstHalf = D.terms.take s` and `secondHalf = D.terms.drop s`
   (each of length `≤ s`), form `f₁ = MvPoly.ofTerms firstHalf` and
   `f₂ = -(MvPoly.ofTerms secondHalf)` satisfying `f₁ - f₂ = D`, and synthesize explicit
   programs `P = programOfMvPoly f₁`, `Q = programOfMvPoly f₂` (`toMvPoly P = f₁`,
   `toMvPoly Q = f₂`).
4. Conclude that `P` and `Q` are `(d, s)`-bounded-sparse, agree on every `x ∈ H`, yet are
   semantically inequivalent (`¬ ProgramEquivalent P Q`), establishing both
   `exists_indistinguishable_pair_of_lt` and `hitting_set_lower_bound`.

Zero external dependencies: pure Lean 4.36.0 (`Init` and `Std`).
-/

namespace VerifiedDifferentialTesting.HittingSet

open VerifiedDifferentialTesting.Semantics
open VerifiedDifferentialTesting.Algebra

/-! ## Section 1: Enumeration of all `(d + 1)^n` Bounded Monomials -/

/-- Prepend exponent `e` for variable `x_0` onto an `n`-variate monomial. -/
def consMonomial {n : Nat} (e : Nat) (m : Monomial n) : Monomial (n + 1) :=
  ⟨e :: m.exps, by simp [m.hlen]⟩

private theorem consMonomial_injective {n : Nat} {e₁ e₂ : Nat} {m₁ m₂ : Monomial n}
    (h : consMonomial e₁ m₁ = consMonomial e₂ m₂) : e₁ = e₂ ∧ m₁ = m₂ := by
  cases m₁ with | mk exps₁ hlen₁ =>
  cases m₂ with | mk exps₂ hlen₂ =>
  simp only [consMonomial, Monomial.mk.injEq, List.cons.injEq] at h
  exact ⟨h.1, by simp [h.2]⟩

private theorem get_consMonomial_zero {n : Nat} (e : Nat) (m : Monomial n) :
    (consMonomial e m).get ⟨0, Nat.zero_lt_succ n⟩ = e := rfl

private theorem get_consMonomial_succ {n : Nat} (e : Nat) (m : Monomial n)
    (k : Nat) (hk : k + 1 < n + 1) :
    (consMonomial e m).get ⟨k + 1, hk⟩ = m.get ⟨k, by omega⟩ := rfl

/-- **T12 (Bounded Monomial Enumeration)**: Enumerates all `(d + 1)^n` distinct monomials
over `n` variables with individual-variable degree at most `d`. -/
def allBoundedMonomials : (n d : Nat) → List (Monomial n)
  | 0, _ => [Monomial.zero 0]
  | n + 1, d =>
    (List.range (d + 1)).flatMap (fun e =>
      (allBoundedMonomials n d).map (consMonomial e))

private theorem list_sum_map_const {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]
    omega

/-- **T12**: There are exactly `(d + 1)^n` monomials in `allBoundedMonomials n d`. -/
theorem allBoundedMonomials_length (n d : Nat) :
    (allBoundedMonomials n d).length = (d + 1) ^ n := by
  induction n with
  | zero => simp [allBoundedMonomials]
  | succ n ih =>
    simp only [allBoundedMonomials, List.length_flatMap, List.length_map, ih]
    rw [list_sum_map_const, List.length_range, Nat.pow_succ, Nat.mul_comm]

private theorem nodup_flatMap_map {α β γ : Type} {l₁ : List α} {l₂ : List β} {f : α → β → γ}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (hinj : ∀ a₁ a₂ b₁ b₂, f a₁ b₁ = f a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂) :
    (l₁.flatMap (fun a => l₂.map (f a))).Nodup := by
  induction l₁ with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.nodup_cons] at h₁
    rcases h₁ with ⟨ha_not, has_nd⟩
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, ih has_nd, ?_⟩
    · exact List.pairwise_map.mpr (h₂.imp (fun hne heq => hne (hinj a a _ _ heq).2))
    · intro x hx₁ y hy₂ hxy
      subst hxy
      rcases List.mem_map.mp hx₁ with ⟨b₁, _, rfl⟩
      rcases List.mem_flatMap.mp hy₂ with ⟨a', ha', hmem'⟩
      rcases List.mem_map.mp hmem' with ⟨b₂, _, heq⟩
      have haeq : a' = a := (hinj a' a b₂ b₁ heq).1
      exact ha_not (haeq ▸ ha')

/-- **T12**: All monomials in `allBoundedMonomials n d` are pairwise distinct. -/
theorem allBoundedMonomials_nodup (n d : Nat) :
    (allBoundedMonomials n d).Nodup := by
  induction n with
  | zero => simp [allBoundedMonomials]
  | succ n ih =>
    exact nodup_flatMap_map List.nodup_range ih
      (fun _ _ _ _ h => consMonomial_injective h)

/-- **T12**: Every monomial in `allBoundedMonomials n d` has every exponent `≤ d`. -/
theorem allBoundedMonomials_bounded (n d : Nat) :
    ∀ m ∈ allBoundedMonomials n d, ∀ i : Fin n, m.get i ≤ d := by
  induction n with
  | zero =>
    intro _ _ i
    exact nomatch i
  | succ n ih =>
    intro m hm i
    simp only [allBoundedMonomials, List.mem_flatMap, List.mem_map, List.mem_range] at hm
    rcases hm with ⟨e, he, m', hm', rfl⟩
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero =>
      rw [get_consMonomial_zero]
      omega
    | succ k =>
      rw [get_consMonomial_succ]
      exact ih m' hm' ⟨k, by omega⟩

/-! ## Section 2: `MvPoly.ofTerms` and `finSum` Auxiliary Lemmas -/

private theorem sparsity_ofTerms_le {n : Nat} (ts : List (Monomial n × Rat)) :
    (MvPoly.ofTerms ts).sparsity ≤ ts.length := by
  induction ts with
  | nil => exact Nat.le_refl 0
  | cons p rest ih =>
    rcases p with ⟨m, c⟩
    have hcons : MvPoly.ofTerms ((m, c) :: rest) = MvPoly.monomial m c + MvPoly.ofTerms rest := rfl
    rw [hcons, List.length_cons]
    have hadd := MvPoly.sparsity_add_le (MvPoly.monomial m c) (MvPoly.ofTerms rest)
    have hmon := MvPoly.sparsity_monomial_le m c
    omega

private theorem mem_support_ofTerms_subset {n : Nat} (ts : List (Monomial n × Rat))
    (m : Monomial n) (hm : m ∈ (MvPoly.ofTerms ts).support) :
    m ∈ ts.map Prod.fst := by
  rw [MvPoly.mem_support_iff, MvPoly.coeff_ofTerms] at hm
  exact Decidable.byContradiction fun hnot => by
    apply hm
    apply rat_sum_map_eq_zero
    intro p hp
    have hne : p.1 ≠ m := fun heq => hnot (List.mem_map.mpr ⟨p, hp, heq⟩)
    simp [hne]

private theorem ofTerms_append {n : Nat} (l₁ l₂ : List (Monomial n × Rat)) :
    MvPoly.ofTerms (l₁ ++ l₂) = MvPoly.ofTerms l₁ + MvPoly.ofTerms l₂ := by
  apply MvPoly.ext
  intro m
  rw [MvPoly.coeff_add, MvPoly.coeff_ofTerms, MvPoly.coeff_ofTerms, MvPoly.coeff_ofTerms,
    List.map_append, rat_sum_append]

private theorem lookup_eq_sum_ite {n : Nat} {l : List (Monomial n × Rat)}
    (hs : l.Pairwise (fun a b => a.1.lt b.1)) (m : Monomial n) :
    SparseAssoc.lookup l m = (l.map (fun p => if p.1 = m then p.2 else 0)).sum := by
  induction l with
  | nil => simp [SparseAssoc.lookup]
  | cons p rest ih =>
    rcases p with ⟨m', c⟩
    rw [List.pairwise_cons] at hs
    simp only [SparseAssoc.lookup, List.map_cons, List.sum_cons]
    by_cases heq : m' = m
    · subst heq
      simp only [↓reduceIte]
      have htail : (rest.map (fun q => if q.1 = m' then q.2 else 0)).sum = 0 := by
        apply rat_sum_map_eq_zero
        intro q hq
        have hlt : m'.lt q.1 := hs.1 q hq
        have hne : q.1 ≠ m' := fun h => Monomial.lt_irrefl m' (h ▸ hlt)
        simp [hne]
      rw [htail, Rat.add_zero]
    · simp only [heq, ↓reduceIte, Rat.zero_add]
      exact ih hs.2

private theorem ofTerms_terms {n : Nat} (f : MvPoly n) :
    MvPoly.ofTerms f.terms = f := by
  apply MvPoly.ext
  intro m
  rw [MvPoly.coeff_ofTerms, MvPoly.coeff, lookup_eq_sum_ite f.sorted]

private theorem finRange_map_sum_eq_finSum {q : Nat} (f : Fin q → Rat) :
    ((List.finRange q).map f).sum = Algebra.finSum f := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Algebra.finSum_succ_head]
    congr 1
    exact ih (fun i => f i.succ)

private theorem nodup_getElem_inj {α : Type} {l : List α} (hnd : l.Nodup)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hnot, hnd_tl⟩
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exfalso
        apply hnot
        rw [heq]
        exact List.getElem_mem (by simp at hj; omega)
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exfalso
        apply hnot
        rw [← heq]
        exact List.getElem_mem (by simp at hi; omega)
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        have := ih hnd_tl (by simp at hi; omega) (by simp at hj; omega) heq
        omega

/-! ## Section 3: Explicit Program Synthesis from Polynomials (`programOfMvPoly`) -/

/-- Synthesize `x_i ^ k` as an arithmetic `Program n`. -/
def progVarPow {n : Nat} (i : Fin n) : Nat → Semantics.Program n
  | 0 => .const 1
  | k + 1 => .mul (progVarPow i k) (.var i)

private theorem eval_progVarPow {n : Nat} (i : Fin n) (k : Nat) (x : Fin n → Rat) :
    Semantics.eval (progVarPow i k) x = (x i) ^ k := by
  induction k with
  | zero => simp [progVarPow, Rat.pow_zero]
  | succ k ih =>
    simp [progVarPow, ih, Rat.pow_succ]

/-- Synthesize the product of a list of arithmetic programs. -/
def progProd {n : Nat} : List (Semantics.Program n) → Semantics.Program n
  | [] => .const 1
  | p :: ps => .mul p (progProd ps)

private theorem eval_progProd {n : Nat} (ps : List (Semantics.Program n)) (x : Fin n → Rat) :
    Semantics.eval (progProd ps) x = (ps.map (fun p => Semantics.eval p x)).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [progProd, Semantics.eval_mul, List.map_cons, ih]
    rfl

/-- Synthesize a monomial `m : Monomial n` as an explicit `Program n`. -/
def progMonomial {n : Nat} (m : Monomial n) : Semantics.Program n :=
  progProd ((List.finRange n).map (fun i => progVarPow i (m.get i)))

private theorem eval_progMonomial {n : Nat} (m : Monomial n) (x : Fin n → Rat) :
    Semantics.eval (progMonomial m) x = m.eval x := by
  rw [progMonomial, eval_progProd, List.map_map, Monomial.eval]
  congr 1
  apply List.map_congr_left
  intro i _
  exact eval_progVarPow i (m.get i) x

/-- Synthesize a list of `(monomial, coefficient)` terms as an explicit `Program n`. -/
def programOfTerms {n : Nat} : List (Monomial n × Rat) → Semantics.Program n
  | [] => .const 0
  | (m, c) :: rest => .add (.mul (.const c) (progMonomial m)) (programOfTerms rest)

private theorem eval_programOfTerms {n : Nat} (ts : List (Monomial n × Rat)) (x : Fin n → Rat) :
    Semantics.eval (programOfTerms ts) x =
      (ts.map (fun (m, c) => c * m.eval x)).sum := by
  induction ts with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨m, c⟩
    simp only [programOfTerms, Semantics.eval_add, Semantics.eval_mul, Semantics.eval_const,
      eval_progMonomial, ih, List.map_cons, List.sum_cons]

/-- Compilation of `programOfTerms ts` reproduces `MvPoly.ofTerms ts`. -/
theorem toMvPoly_programOfTerms {n : Nat} (ts : List (Monomial n × Rat)) :
    Semantics.toMvPoly (programOfTerms ts) = MvPoly.ofTerms ts := by
  apply (Semantics.mvPoly_eq_iff_eval_eq_all _ _).mp
  intro x
  rw [← Semantics.eval_eq_polynomial_eval, eval_programOfTerms, MvPoly.eval_ofTerms]

/-- Synthesize an arbitrary canonical polynomial `f : MvPoly n` as an explicit `Program n`. -/
def programOfMvPoly {n : Nat} (f : MvPoly n) : Semantics.Program n :=
  programOfTerms f.terms

/-- Evaluating `programOfMvPoly f` at `x` equals `f.eval x`. -/
theorem eval_programOfMvPoly {n : Nat} (f : MvPoly n) (x : Fin n → Rat) :
    Semantics.eval (programOfMvPoly f) x = f.eval x :=
  eval_programOfTerms f.terms x

/-- Compiling `programOfMvPoly f` recovers `f` identically. -/
theorem toMvPoly_programOfMvPoly {n : Nat} (f : MvPoly n) :
    Semantics.toMvPoly (programOfMvPoly f) = f := by
  rw [programOfMvPoly, toMvPoly_programOfTerms, ofTerms_terms]

/-! ## Section 4: Nonzero Kernel Polynomial and Main Lower Bound Theorems (T12) -/

/-- **T12 (Nonzero Vanishing Difference Polynomial)**:
If `H.length < min (2 * s) ((d + 1) ^ n)`, there exists a nonzero polynomial `D : MvPoly n`
of individual-variable degree `≤ d` and sparsity `≤ min (2 * s) ((d + 1) ^ n)` (hence `≤ 2 * s`)
that vanishes at every point `x ∈ H`. -/
theorem exists_vanishing_nonzero_poly (n d s : Nat) (H : List (Fin n → Rat))
    (hlt : H.length < min (2 * s) ((d + 1) ^ n)) :
    ∃ D : MvPoly n,
      D ≠ 0 ∧
      D.degBounded d ∧
      D.sparsity ≤ min (2 * s) ((d + 1) ^ n) ∧
      ∀ x ∈ H, D.eval x = 0 := by
  let q : Nat := min (2 * s) ((d + 1) ^ n)
  have hq_le_pow : q ≤ (d + 1) ^ n := Nat.min_le_right _ _
  let mons : List (Monomial n) := (allBoundedMonomials n d).take q
  have hmons_len : mons.length = q := by
    simp only [mons, List.length_take, allBoundedMonomials_length]
    omega
  have hmons_nd : mons.Nodup :=
    (allBoundedMonomials_nodup n d).sublist (List.take_sublist q _)
  have hmons_bdd : ∀ m ∈ mons, ∀ i : Fin n, m.get i ≤ d := by
    intro m hm i
    exact allBoundedMonomials_bounded n d m (List.mem_of_mem_take hm) i
  let mon : Fin q → Monomial n := fun j => mons[j.1]'(by rw [hmons_len]; exact j.2)
  have hmon_inj : ∀ j₁ j₂ : Fin q, mon j₁ = mon j₂ → j₁ = j₂ := by
    intro j₁ j₂ heq
    apply Fin.ext
    exact nodup_getElem_inj hmons_nd (by rw [hmons_len]; exact j₁.2)
      (by rw [hmons_len]; exact j₂.2) heq
  let evalMat : (Fin n → Rat) → Fin q → Rat := fun x j => (mon j).eval x
  rcases Algebra.exists_nonzero_kernel_vec_list H evalMat hlt with ⟨c, ⟨j₀, hj₀⟩, hker⟩
  let ts : List (Monomial n × Rat) := (List.finRange q).map (fun j => (mon j, c j))
  let D : MvPoly n := MvPoly.ofTerms ts
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · -- D ≠ 0
    intro hD0
    have hcoeff : D.coeff (mon j₀) = c j₀ := by
      rw [MvPoly.coeff_ofTerms]
      simp only [ts, List.map_map, Function.comp_def]
      have hsingle := rat_sum_map_eq_single (List.finRange q)
        (fun j => if mon j = mon j₀ then c j else 0) j₀
        (List.nodup_finRange q) (List.mem_finRange j₀)
        (fun j _ hne => by
          have hmne : mon j ≠ mon j₀ := fun h => hne (hmon_inj j j₀ h)
          simp [hmne])
      simpa using hsingle
    have h0 : D.coeff (mon j₀) = 0 := by rw [hD0, MvPoly.coeff_zero]
    exact hj₀ (hcoeff.symm.trans h0)
  · -- D.degBounded d
    intro m hm i
    have hmem_fst : m ∈ ts.map Prod.fst := mem_support_ofTerms_subset ts m hm
    simp only [ts, List.map_map] at hmem_fst
    rcases List.mem_map.mp hmem_fst with ⟨j, _, rfl⟩
    exact hmons_bdd (mon j) (List.getElem_mem _) i
  · -- D.sparsity ≤ q
    have hsp : D.sparsity ≤ ts.length := sparsity_ofTerms_le ts
    have hts_len : ts.length = q := by simp [ts]
    rw [hts_len] at hsp
    exact hsp
  · -- ∀ x ∈ H, D.eval x = 0
    intro x hx
    rw [MvPoly.eval_ofTerms]
    simp only [ts, List.map_map]
    change ((List.finRange q).map (fun j => c j * evalMat x j)).sum = 0
    rw [finRange_map_sum_eq_finSum]
    exact hker x hx

/-- **T12 (Counterexample Pair Existence)**:
Whenever a finite test set `H : List (Fin n → Rat)` has fewer than `min (2 * s) ((d + 1) ^ n)`
points, there exist two explicit `(d, s)`-bounded-sparse arithmetic programs `P, Q : Program n`
that agree on every point in `H` yet are not semantically equivalent. -/
theorem exists_indistinguishable_pair_of_lt (n d s : Nat) (H : List (Fin n → Rat))
    (hlt : H.length < min (2 * s) ((d + 1) ^ n)) :
    ∃ P Q : Semantics.Program n,
      Algebra.IsBoundedSparse P d s ∧
      Algebra.IsBoundedSparse Q d s ∧
      (∀ x ∈ H, Semantics.eval P x = Semantics.eval Q x) ∧
      ¬ Semantics.ProgramEquivalent P Q := by
  rcases exists_vanishing_nonzero_poly n d s H hlt with ⟨D, hDne, hDdeg, hDsp, hDvan⟩
  let firstHalf : List (Monomial n × Rat) := D.terms.take s
  let secondHalf : List (Monomial n × Rat) := D.terms.drop s
  let f₁ : MvPoly n := MvPoly.ofTerms firstHalf
  let f₂ : MvPoly n := -(MvPoly.ofTerms secondHalf)
  have hdiff : f₁ - f₂ = D := by
    have hsub_neg : f₁ - f₂ = MvPoly.ofTerms firstHalf + MvPoly.ofTerms secondHalf := by
      apply MvPoly.ext
      intro m
      simp only [f₁, f₂, MvPoly.coeff_sub, MvPoly.coeff_neg, MvPoly.coeff_add]
      grind
    rw [hsub_neg, ← ofTerms_append, List.take_append_drop, ofTerms_terms]
  have hf₁_deg : f₁.degBounded d := by
    intro m hm i
    have hmem : m ∈ firstHalf.map Prod.fst := mem_support_ofTerms_subset firstHalf m hm
    rcases List.mem_map.mp hmem with ⟨p, hp, rfl⟩
    have hpD : p ∈ D.terms := List.mem_of_mem_take hp
    exact hDdeg p.1 (List.mem_map.mpr ⟨p, hpD, rfl⟩) i
  have hf₁_sp : f₁.sparsity ≤ s := by
    have h1 : f₁.sparsity ≤ firstHalf.length := sparsity_ofTerms_le firstHalf
    have h2 : firstHalf.length ≤ s := by
      simp only [firstHalf, List.length_take]
      exact Nat.min_le_left _ _
    exact Nat.le_trans h1 h2
  have hf₂_deg : f₂.degBounded d := by
    apply MvPoly.degBounded_neg
    intro m hm i
    have hmem : m ∈ secondHalf.map Prod.fst := mem_support_ofTerms_subset secondHalf m hm
    rcases List.mem_map.mp hmem with ⟨p, hp, rfl⟩
    have hpD : p ∈ D.terms := List.mem_of_mem_drop hp
    exact hDdeg p.1 (List.mem_map.mpr ⟨p, hpD, rfl⟩) i
  have hf₂_sp : f₂.sparsity ≤ s := by
    rw [MvPoly.sparsity_neg]
    have h1 := sparsity_ofTerms_le secondHalf
    have h2 : secondHalf.length = D.terms.length - s := List.length_drop
    have hDlen : D.terms.length ≤ 2 * s := Nat.le_trans hDsp (Nat.min_le_left _ _)
    omega
  let P : Semantics.Program n := programOfMvPoly f₁
  let Q : Semantics.Program n := programOfMvPoly f₂
  refine ⟨P, Q, ?_, ?_, ?_, ?_⟩
  · -- Algebra.IsBoundedSparse P d s
    unfold Algebra.IsBoundedSparse
    rw [toMvPoly_programOfMvPoly]
    exact ⟨hf₁_deg, hf₁_sp⟩
  · -- Algebra.IsBoundedSparse Q d s
    unfold Algebra.IsBoundedSparse
    rw [toMvPoly_programOfMvPoly]
    exact ⟨hf₂_deg, hf₂_sp⟩
  · -- ∀ x ∈ H, Semantics.eval P x = Semantics.eval Q x
    intro x hx
    rw [eval_programOfMvPoly, eval_programOfMvPoly]
    have hsub0 : f₁.eval x - f₂.eval x = 0 := by
      rw [← MvPoly.eval_sub, hdiff]
      exact hDvan x hx
    grind
  · -- ¬ Semantics.ProgramEquivalent P Q
    intro heq
    have hzero := (Semantics.equiv_iff_polynomial_sub_eq_zero P Q).mp heq
    rw [toMvPoly_programOfMvPoly, toMvPoly_programOfMvPoly, hdiff] at hzero
    exact hDne hzero

/-- **T12 (Universal Hitting Set Lower Bound — P3.3)**:
Any finite test set `H : List (Fin n → Rat)` that is complete for differential testing of
all `(d, s)`-bounded-sparse arithmetic programs over `Rat^n` must contain at least
`min (2 * s) ((d + 1) ^ n)` test points. -/
theorem hitting_set_lower_bound (n d s : Nat) (H : List (Fin n → Rat))
    (hcomplete : ∀ P Q : Semantics.Program n,
      Algebra.IsBoundedSparse P d s → Algebra.IsBoundedSparse Q d s →
      (∀ x ∈ H, Semantics.eval P x = Semantics.eval Q x) →
      Semantics.ProgramEquivalent P Q) :
    min (2 * s) ((d + 1) ^ n) ≤ H.length := by
  match Nat.lt_or_ge H.length (min (2 * s) ((d + 1) ^ n)) with
  | Or.inr hle => exact hle
  | Or.inl hlt =>
    exfalso
    rcases exists_indistinguishable_pair_of_lt n d s H hlt with ⟨P, Q, hP, hQ, hagree, hne⟩
    exact hne (hcomplete P Q hP hQ hagree)

end VerifiedDifferentialTesting.HittingSet
