import VerifiedDifferentialTesting.Semantics.PolynomialSemantics

/-!
# Program Equivalence Reduction to Polynomial Identity Testing (Roadmap Task T02)

Defines semantic equivalence of arithmetic programs (`ProgramEquivalent`) and rooted
straight-line programs (`SLPEquivalent`), proves the fundamental multivariate vanishing
theorem over the infinite field `Rat` (`mvPoly_eq_zero_of_eval_eq_zero_all`), and
establishes the exact reductions:
- `equiv_iff_polynomial_eq`: `ProgramEquivalent P Q ↔ toMvPoly P = toMvPoly Q`
- `equiv_iff_polynomial_sub_eq_zero`: `ProgramEquivalent P Q ↔ toMvPoly P - toMvPoly Q = 0`
- `slp_equiv_iff_polynomial_sub_eq_zero`:
  `SLPEquivalent S₁ S₂ ↔ toMvPolyRootedSLP S₁ - toMvPolyRootedSLP S₂ = 0`
-/

namespace VerifiedDifferentialTesting.Semantics

/-- Two arithmetic programs over `n` rational variables are semantically equivalent iff
they agree on every rational input assignment. -/
def ProgramEquivalent {n : Nat} (P Q : Program n) : Prop :=
  ∀ x : Fin n → Rat, eval P x = eval Q x

/-- Two rooted straight-line programs over `n` rational variables are semantically equivalent
iff they agree on every rational input assignment. -/
def SLPEquivalent {n : Nat} (S₁ S₂ : RootedSLP n) : Prop :=
  ∀ x : Fin n → Rat, evalRootedSLP S₁ x = evalRootedSLP S₂ x

/-! ## Coordinate Slicing Helpers for Multivariate Vanishing -/

section MultivariateVanishing

private theorem rat_prod_cons (a : Rat) (l : List Rat) :
    (a :: l).prod = a * l.prod := rfl

/-- Prepend scalar `t` to vector `y : Fin n → Rat` to form an assignment in `Fin (n + 1) → Rat`. -/
private def consVec {n : Nat} (t : Rat) (y : Fin n → Rat) (j : Fin (n + 1)) : Rat :=
  if h : j.val = 0 then t else y ⟨j.val - 1, by omega⟩

private theorem consVec_zero {n : Nat} (t : Rat) (y : Fin n → Rat) :
    consVec t y ⟨0, Nat.zero_lt_succ n⟩ = t := by
  simp [consVec]

private theorem consVec_succ {n : Nat} (t : Rat) (y : Fin n → Rat) (i : Fin n) :
    consVec t y i.succ = y i := by
  simp [consVec]

/-- Exponent of the first variable `x_0` in a monomial of arity `n + 1`. -/
private def headExp {n : Nat} (m : Monomial (n + 1)) : Nat :=
  m.get ⟨0, Nat.zero_lt_succ n⟩

/-- Monomial in the remaining `n` variables `x_1, ..., x_n`. -/
private def tailMonomial {n : Nat} (m : Monomial (n + 1)) : Monomial n :=
  Monomial.ofFn (fun i => m.get i.succ)

/-- Reconstruct an `(n + 1)`-variate monomial from exponent `e` of `x_0` and tail monomial `m'`. -/
private def consMonomial {n : Nat} (e : Nat) (m' : Monomial n) : Monomial (n + 1) :=
  Monomial.ofFn (fun j => if h : j.val = 0 then e else m'.get ⟨j.val - 1, by omega⟩)

private theorem headExp_consMonomial {n : Nat} (e : Nat) (m' : Monomial n) :
    headExp (consMonomial e m') = e := by
  simp [headExp, consMonomial]

private theorem tailMonomial_consMonomial {n : Nat} (e : Nat) (m' : Monomial n) :
    tailMonomial (consMonomial e m') = m' := by
  apply Monomial.ext
  intro i
  simp [tailMonomial, consMonomial, Fin.succ_ne_zero]

private theorem consMonomial_head_tail {n : Nat} (m : Monomial (n + 1)) :
    consMonomial (headExp m) (tailMonomial m) = m := by
  apply Monomial.ext
  intro j
  simp only [consMonomial, Monomial.get_ofFn]
  split
  · rename_i hj
    have h0 : j = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hj
    subst h0
    rfl
  · rename_i hj
    simp only [tailMonomial, Monomial.get_ofFn]
    congr 1
    apply Fin.ext
    simp only [Fin.val_succ]
    omega

private theorem eq_consMonomial_iff {n : Nat} (m : Monomial (n + 1)) (e : Nat) (m' : Monomial n) :
    m = consMonomial e m' ↔ headExp m = e ∧ tailMonomial m = m' := by
  constructor
  · rintro rfl
    exact ⟨headExp_consMonomial e m', tailMonomial_consMonomial e m'⟩
  · rintro ⟨he, hm'⟩
    rw [← he, ← hm', consMonomial_head_tail]

private theorem monomial_eval_consVec {n : Nat} (m : Monomial (n + 1)) (t : Rat) (y : Fin n → Rat) :
    m.eval (consVec t y) = t ^ headExp m * (tailMonomial m).eval y := by
  unfold Monomial.eval
  rw [List.finRange_succ, List.map_cons, rat_prod_cons, List.map_map]
  have h0 : (0 : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ := rfl
  rw [h0, consVec_zero]
  congr 1
  congr 1
  apply List.map_congr_left
  intro i _
  simp [consVec_succ, tailMonomial]

/-- Partial evaluation of `f : MvPoly (n + 1)` at the tail coordinates `y : Fin n → Rat`,
yielding a canonical univariate polynomial in the first variable `x_0`. -/
private def partialEvalTail {n : Nat} (f : MvPoly (n + 1)) (y : Fin n → Rat) : UniPoly :=
  UniPoly.ofTerms (f.terms.map (fun p => (headExp p.1, p.2 * (tailMonomial p.1).eval y)))

private theorem eval_partialEvalTail {n : Nat} (f : MvPoly (n + 1)) (t : Rat) (y : Fin n → Rat) :
    (partialEvalTail f y).eval t = f.eval (consVec t y) := by
  rw [partialEvalTail, UniPoly.eval_ofTerms, List.map_map, MvPoly.eval_eq_sum]
  apply rat_sum_map_congr
  intro p _
  rcases p with ⟨m, c⟩
  simp only [Function.comp_apply]
  rw [monomial_eval_consVec]
  grind

/-- Coefficient of `x_0 ^ e` in `f : MvPoly (n + 1)` as an `n`-variate polynomial in `x_1, ..., x_n`. -/
private def sliceHead {n : Nat} (f : MvPoly (n + 1)) (e : Nat) : MvPoly n :=
  MvPoly.ofTerms (f.terms.map (fun p => (tailMonomial p.1, if headExp p.1 = e then p.2 else 0)))

private theorem eval_sliceHead {n : Nat} (f : MvPoly (n + 1)) (e : Nat) (y : Fin n → Rat) :
    (sliceHead f e).eval y = (partialEvalTail f y).coeff e := by
  rw [sliceHead, MvPoly.eval_ofTerms, partialEvalTail, UniPoly.coeff_ofTerms,
    List.map_map, List.map_map]
  apply rat_sum_map_congr
  intro p _
  rcases p with ⟨m, c⟩
  simp only [Function.comp_apply]
  split <;> simp [Rat.zero_mul]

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

private theorem coeff_sliceHead {n : Nat} (f : MvPoly (n + 1)) (e : Nat) (m' : Monomial n) :
    (sliceHead f e).coeff m' = f.coeff (consMonomial e m') := by
  rw [sliceHead, MvPoly.coeff_ofTerms, List.map_map, MvPoly.coeff, lookup_eq_sum_ite f.sorted]
  apply rat_sum_map_congr
  intro p _
  rcases p with ⟨m, c⟩
  simp only [Function.comp_apply]
  split
  · rename_i htail
    split
    · rename_i hhead
      have hmeq : m = consMonomial e m' := (eq_consMonomial_iff m e m').mpr ⟨hhead, htail⟩
      simp [hmeq]
    · rename_i hhead
      have hmne : m ≠ consMonomial e m' := fun h => hhead ((eq_consMonomial_iff m e m').mp h).1
      simp [hmne]
  · rename_i htail
    have hmne : m ≠ consMonomial e m' := fun h => htail ((eq_consMonomial_iff m e m').mp h).2
    simp [hmne]

end MultivariateVanishing

/-- **Fundamental Multivariate Vanishing Theorem over `Rat`**:
If a canonical multivariate polynomial `f : MvPoly n` vanishes at every rational point
`x : Fin n → Rat`, then `f = 0`. Proved by induction on `n` via coordinate slicing and
`UniPoly.eq_zero_of_eval_eq_zero_all`. -/
theorem mvPoly_eq_zero_of_eval_eq_zero_all {n : Nat} (f : MvPoly n)
    (h : ∀ x : Fin n → Rat, f.eval x = 0) : f = 0 := by
  induction n with
  | zero =>
    let x0 : Fin 0 → Rat := fun i => nomatch i
    cases hf : f.terms with
    | nil =>
      exact (MvPoly.sparsity_eq_zero_iff f).mp (by simp [MvPoly.sparsity, hf])
    | cons p rest =>
      rcases p with ⟨m, c⟩
      exfalso
      have hm0 : m = Monomial.zero 0 := Monomial.ext (fun i => nomatch i)
      cases rest with
      | nil =>
        have hev := h x0
        rw [MvPoly.eval_eq_sum, hf] at hev
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          Rat.add_zero, hm0, Monomial.eval_zero, Rat.mul_one] at hev
        have hnz : c ≠ 0 := f.nonzero (m, c) (by rw [hf]; exact List.mem_cons_self ..)
        exact hnz hev
      | cons q rest' =>
        have hsorted := f.sorted
        rw [hf, List.pairwise_cons] at hsorted
        have hlt : m.lt q.1 := hsorted.1 q (List.mem_cons_self ..)
        have hmq : m = q.1 := Monomial.ext (fun i => nomatch i)
        exact Monomial.lt_irrefl m (hmq ▸ hlt)
  | succ n ih =>
    have hslice_zero : ∀ e : Nat, sliceHead f e = 0 := by
      intro e
      apply ih (sliceHead f e)
      intro y
      have huni : partialEvalTail f y = 0 := by
        apply UniPoly.eq_zero_of_eval_eq_zero_all
        intro t
        rw [eval_partialEvalTail]
        exact h (consVec t y)
      rw [eval_sliceHead, huni, UniPoly.coeff_zero]
    apply MvPoly.ext
    intro m
    rw [MvPoly.coeff_zero]
    have hcoeff := coeff_sliceHead f (headExp m) (tailMonomial m)
    rw [consMonomial_head_tail, hslice_zero (headExp m), MvPoly.coeff_zero] at hcoeff
    exact hcoeff.symm

/-- Two canonical multivariate polynomials are equal iff their difference is zero. -/
theorem mvPoly_sub_eq_zero_iff {n : Nat} (f g : MvPoly n) :
    f - g = 0 ↔ f = g := by
  constructor
  · intro hsub
    apply MvPoly.ext
    intro m
    have hm : (f - g).coeff m = (0 : MvPoly n).coeff m := congrArg (fun p => p.coeff m) hsub
    rw [MvPoly.coeff_sub, MvPoly.coeff_zero] at hm
    grind
  · rintro rfl
    exact MvPoly.sub_self f

/-- Two canonical multivariate polynomials are equal iff they agree at every rational point. -/
theorem mvPoly_eq_iff_eval_eq_all {n : Nat} (f g : MvPoly n) :
    (∀ x : Fin n → Rat, f.eval x = g.eval x) ↔ f = g := by
  constructor
  · intro hev
    have hsub : f - g = 0 := by
      apply mvPoly_eq_zero_of_eval_eq_zero_all
      intro x
      rw [MvPoly.eval_sub, hev x]
      grind
    exact (mvPoly_sub_eq_zero_iff f g).mp hsub
  · rintro rfl _
    rfl

/-- **T02 (Program Equivalence ↔ Polynomial Equality)**: Two arithmetic programs are
semantically equivalent over `Rat^n` iff their compiled canonical polynomials are equal. -/
theorem equiv_iff_polynomial_eq {n : Nat} (P Q : Program n) :
    ProgramEquivalent P Q ↔ toMvPoly P = toMvPoly Q := by
  constructor
  · intro heq
    apply (mvPoly_eq_iff_eval_eq_all (toMvPoly P) (toMvPoly Q)).mp
    intro x
    rw [← eval_eq_polynomial_eval P x, ← eval_eq_polynomial_eval Q x]
    exact heq x
  · intro hpoly x
    rw [eval_eq_polynomial_eval P x, eval_eq_polynomial_eval Q x, hpoly]

/-- **T02 (Program Equivalence ↔ Difference Polynomial Vanishing)**: Two arithmetic programs
are semantically equivalent over `Rat^n` iff their difference polynomial is identically zero. -/
theorem equiv_iff_polynomial_sub_eq_zero {n : Nat} (P Q : Program n) :
    ProgramEquivalent P Q ↔ toMvPoly P - toMvPoly Q = 0 := by
  rw [equiv_iff_polynomial_eq, mvPoly_sub_eq_zero_iff]

/-- **T02 (SLP Equivalence ↔ Polynomial Equality)**: Two rooted straight-line programs are
semantically equivalent over `Rat^n` iff their compiled canonical polynomials are equal. -/
theorem slp_equiv_iff_polynomial_eq {n : Nat} (S₁ S₂ : RootedSLP n) :
    SLPEquivalent S₁ S₂ ↔ toMvPolyRootedSLP S₁ = toMvPolyRootedSLP S₂ := by
  constructor
  · intro heq
    apply (mvPoly_eq_iff_eval_eq_all (toMvPolyRootedSLP S₁) (toMvPolyRootedSLP S₂)).mp
    intro x
    rw [← evalRootedSLP_eq_polynomial_eval S₁ x, ← evalRootedSLP_eq_polynomial_eval S₂ x]
    exact heq x
  · intro hpoly x
    rw [evalRootedSLP_eq_polynomial_eval S₁ x, evalRootedSLP_eq_polynomial_eval S₂ x, hpoly]

/-- **T02 (SLP Equivalence ↔ Difference Polynomial Vanishing)**: Two rooted straight-line
programs are semantically equivalent over `Rat^n` iff their difference polynomial is zero. -/
theorem slp_equiv_iff_polynomial_sub_eq_zero {n : Nat} (S₁ S₂ : RootedSLP n) :
    SLPEquivalent S₁ S₂ ↔ toMvPolyRootedSLP S₁ - toMvPolyRootedSLP S₂ = 0 := by
  rw [slp_equiv_iff_polynomial_eq, mvPoly_sub_eq_zero_iff]

end VerifiedDifferentialTesting.Semantics
