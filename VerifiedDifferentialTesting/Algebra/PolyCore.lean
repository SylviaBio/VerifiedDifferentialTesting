import Init.Data.Rat.Lemmas
import Std

/-!
# Canonical Sparse Polynomials over `Rat`

Zero-dependency Lean 4.36.0 core algebra library providing:
1. `Monomial n`: fixed-length exponent vectors with strict lexicographic monomial order
   and rational evaluation.
2. `UniPoly`: canonical sparse univariate polynomials over `Rat` (strictly sorted,
   nonzero terms) with ring laws, evaluation, normalization (`ofTerms`), sparsity/support
   bounds, integral domain property, linear division (`divByLinear`), finite root bound,
   and vanishing-implies-zero.
3. `MvPoly n`: canonical sparse multivariate polynomials over `Rat` (strictly sorted by
   `Monomial.lt`, nonzero terms) with ring laws, evaluation, normalization (`ofTerms`),
   integral domain property, and support/sparsity/degree bounds.

Roadmap alignment: L3 algebraic foundation for T01–T03 (P1), T04–T08 (P2), and P4–P5.
-/

namespace VerifiedDifferentialTesting

/-! ## Section 0: Elementary `Rat` and `List` helper lemmas -/

section RatListHelpers

theorem rat_pow_one (q : Rat) : q ^ 1 = q := by
  rw [Rat.pow_succ, Rat.pow_zero, Rat.one_mul]

theorem rat_one_pow (k : Nat) : (1 : Rat) ^ k = 1 := by
  induction k with
  | zero => exact Rat.pow_zero 1
  | succ k ih => rw [Rat.pow_succ, ih, Rat.mul_one]

theorem rat_pow_add (q : Rat) (a b : Nat) : q ^ (a + b) = q ^ a * q ^ b := by
  induction b with
  | zero => rw [Nat.add_zero, Rat.pow_zero, Rat.mul_one]
  | succ b ih =>
    rw [Nat.add_succ, Rat.pow_succ, ih, Rat.pow_succ, Rat.mul_assoc]

theorem rat_mul_pow (a b : Rat) (k : Nat) : (a * b) ^ k = a ^ k * b ^ k := by
  induction k with
  | zero => simp [Rat.pow_zero]
  | succ k ih =>
    rw [Rat.pow_succ, ih, Rat.pow_succ, Rat.pow_succ]
    grind

theorem rat_sum_append (l₁ l₂ : List Rat) : (l₁ ++ l₂).sum = l₁.sum + l₂.sum := by
  induction l₁ with
  | nil => simp [Rat.zero_add]
  | cons a as ih => simp [List.sum_cons, ih, Rat.add_assoc]

theorem rat_sum_map_mul_left {α : Type} (c : Rat) (l : List α) (f : α → Rat) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp [Rat.mul_zero]
  | cons a as ih =>
    simp [List.sum_cons, ih]
    grind

theorem rat_sum_map_mul_right {α : Type} (c : Rat) (l : List α) (f : α → Rat) :
    (l.map (fun x => f x * c)).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp [Rat.zero_mul]
  | cons a as ih =>
    simp [List.sum_cons, ih]
    grind

theorem rat_sum_map_add {α : Type} (l : List α) (f g : α → Rat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp [Rat.add_zero]
  | cons a as ih =>
    simp [List.sum_cons, ih]
    grind

theorem rat_sum_map_neg {α : Type} (l : List α) (f : α → Rat) :
    (l.map (fun x => -(f x))).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp [List.sum_cons, ih]
    grind

theorem rat_sum_map_zero {α : Type} (l : List α) :
    (l.map (fun _ => (0 : Rat))).sum = 0 := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.sum_cons, ih, Rat.zero_add]

theorem rat_sum_map_eq_zero {α : Type} (l : List α) (f : α → Rat)
    (h : ∀ x ∈ l, f x = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp [List.sum_cons, h a (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem a hx)), Rat.zero_add]

theorem rat_sum_map_congr {α : Type} (l : List α) (f g : α → Rat)
    (h : ∀ x ∈ l, f x = g x) : (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp [List.sum_cons, h a (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem rat_sum_map_swap {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Rat) :
    (l₁.map (fun a => (l₂.map (fun b => f a b)).sum)).sum =
      (l₂.map (fun b => (l₁.map (fun a => f a b)).sum)).sum := by
  induction l₁ with
  | nil =>
    simp
    symm
    exact rat_sum_map_zero l₂
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← rat_sum_map_add]

theorem rat_sum_map_eq_single {α : Type} (l : List α) (f : α → Rat)
    (a : α) (hnodup : l.Nodup) (hmem : a ∈ l) (hzero : ∀ b ∈ l, b ≠ a → f b = 0) :
    (l.map f).sum = f a := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hxnot, hxs⟩
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have htail : (xs.map f).sum = 0 :=
        rat_sum_map_eq_zero xs f (fun b hb => hzero b (List.mem_cons_of_mem a hb) (fun h => hxnot (h ▸ hb)))
      rw [htail, Rat.add_zero]
    · have hxne : x ≠ a := fun h => hxnot (h ▸ hmem')
      have hhead : f x = 0 := hzero x (List.mem_cons_self ..) hxne
      rw [hhead, Rat.zero_add]
      exact ih hxs hmem' (fun b hb => hzero b (List.mem_cons_of_mem x hb))

private theorem rat_prod_cons (a : Rat) (l : List Rat) :
    (a :: l).prod = a * l.prod := rfl

private theorem rat_prod_nil : ([] : List Rat).prod = 1 := rfl

private theorem rat_prod_map_one {α : Type} (l : List α) :
    (l.map (fun _ => (1 : Rat))).prod = 1 := by
  induction l with
  | nil => rfl
  | cons a as ih => rw [List.map_cons, rat_prod_cons, ih, Rat.mul_one]

private theorem rat_prod_map_congr {α : Type} (l : List α) (f g : α → Rat)
    (h : ∀ x ∈ l, f x = g x) : (l.map f).prod = (l.map g).prod := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons, List.map_cons, rat_prod_cons, rat_prod_cons,
      h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem rat_prod_map_mul {α : Type} (l : List α) (f g : α → Rat) :
    (l.map (fun x => f x * g x)).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp [Rat.mul_one]
  | cons a as ih =>
    rw [List.map_cons, List.map_cons, List.map_cons,
      rat_prod_cons, rat_prod_cons, rat_prod_cons, ih]
    grind

private theorem rat_prod_map_ite_eq {α : Type} [DecidableEq α]
    (l : List α) (a : α) (v : Rat) (hnodup : l.Nodup) (hmem : a ∈ l) :
    (l.map (fun x => if x = a then v else (1 : Rat))).prod = v := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hxnot, hxs⟩
    rw [List.map_cons, rat_prod_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp only [↓reduceIte]
      have htail : (xs.map (fun y => if y = a then v else (1 : Rat))).prod = 1 := by
        calc (xs.map (fun y => if y = a then v else (1 : Rat))).prod
            = (xs.map (fun _ => (1 : Rat))).prod := by
              apply rat_prod_map_congr
              intro y hy
              have hne : y ≠ a := fun h => hxnot (h ▸ hy)
              simp [hne]
          _ = 1 := rat_prod_map_one xs
      rw [htail, Rat.mul_one]
    · have hxne : x ≠ a := fun h => hxnot (h ▸ hmem')
      simp only [hxne, ↓reduceIte, Rat.one_mul]
      exact ih hxs hmem'

private theorem pairwise_map_nodup {α β : Type} {R : α → α → Prop} {l : List α}
    (hp : l.Pairwise R) (f : α → β) (himp : ∀ {a b}, R a b → f a ≠ f b) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.pairwise_cons] at hp
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hp.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    exact himp (hp.1 y hy) hfy.symm

end RatListHelpers

/-! ## Section 1: Monomials (`Monomial n`) -/

/-- Strict lexicographic order on `List Nat`. -/
def listLexLt : List Nat → List Nat → Prop
  | [], [] => False
  | [], _ :: _ => True
  | _ :: _, [] => False
  | x :: xs, y :: ys => x < y ∨ (x = y ∧ listLexLt xs ys)

def decListLexLt : (a b : List Nat) → Decidable (listLexLt a b)
  | [], [] => isFalse (by simp [listLexLt])
  | [], _ :: _ => isTrue (by simp [listLexLt])
  | _ :: _, [] => isFalse (by simp [listLexLt])
  | x :: xs, y :: ys =>
    if hlt : x < y then
      isTrue (Or.inl hlt)
    else if heq : x = y then
      match decListLexLt xs ys with
      | isTrue h => isTrue (Or.inr ⟨heq, h⟩)
      | isFalse h => isFalse (by
          simp only [listLexLt, not_or, not_and]
          exact ⟨hlt, fun _ => h⟩)
    else
      isFalse (by
        simp only [listLexLt, not_or, not_and]
        exact ⟨hlt, fun h => absurd h heq⟩)

instance : DecidableRel listLexLt := decListLexLt

theorem listLexLt_irrefl (l : List Nat) : ¬ listLexLt l l := by
  induction l with
  | nil => simp [listLexLt]
  | cons x xs ih =>
    simp only [listLexLt, not_or, not_and]
    exact ⟨Nat.lt_irrefl x, fun _ => ih⟩

theorem listLexLt_trans {a b c : List Nat} (hab : listLexLt a b) (hbc : listLexLt b c) :
    listLexLt a c := by
  induction a generalizing b c with
  | nil =>
    cases b with
    | nil => simp [listLexLt] at hab
    | cons _ _ =>
      cases c with
      | nil => simp [listLexLt] at hbc
      | cons _ _ => simp [listLexLt]
  | cons x xs ih =>
    cases b with
    | nil => simp [listLexLt] at hab
    | cons y ys =>
      cases c with
      | nil => simp [listLexLt] at hbc
      | cons z zs =>
        simp only [listLexLt] at hab hbc ⊢
        rcases hab with hxy | ⟨rfl, hxs⟩
        · rcases hbc with hyz | ⟨rfl, _⟩
          · exact Or.inl (Nat.lt_trans hxy hyz)
          · exact Or.inl hxy
        · rcases hbc with hyz | ⟨rfl, hys⟩
          · exact Or.inl hyz
          · exact Or.inr ⟨rfl, ih hxs hys⟩

theorem listLexLt_trichotomy (a b : List Nat) : listLexLt a b ∨ a = b ∨ listLexLt b a := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact Or.inr (Or.inl rfl)
    | cons _ _ => exact Or.inl (by simp [listLexLt])
  | cons x xs ih =>
    cases b with
    | nil => exact Or.inr (Or.inr (by simp [listLexLt]))
    | cons y ys =>
      rcases Nat.lt_trichotomy x y with hxy | rfl | hyx
      · exact Or.inl (Or.inl hxy)
      · rcases ih ys with hlt | rfl | hgt
        · exact Or.inl (Or.inr ⟨rfl, hlt⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, hgt⟩))
      · exact Or.inr (Or.inr (Or.inl hyx))

private theorem listLexLt_zipWith_add_left {c a b : List Nat}
    (hca : c.length = a.length) (hab : a.length = b.length)
    (hlt : listLexLt a b) :
    listLexLt (List.zipWith (· + ·) c a) (List.zipWith (· + ·) c b) := by
  induction c generalizing a b with
  | nil =>
    cases a <;> cases b <;> simp_all [listLexLt]
  | cons z zs ih =>
    cases a with
    | nil => simp at hca
    | cons x xs =>
      cases b with
      | nil => simp at hab
      | cons y ys =>
        simp only [List.zipWith_cons_cons, listLexLt] at hlt ⊢
        rcases hlt with hxy | ⟨rfl, hxs⟩
        · exact Or.inl (Nat.add_lt_add_left hxy z)
        · exact Or.inr ⟨rfl, ih (by simp_all) (by simp_all) hxs⟩

private theorem listLexLt_zipWith_add_right {a b c : List Nat}
    (hab : a.length = b.length) (hbc : b.length = c.length)
    (hlt : listLexLt a b) :
    listLexLt (List.zipWith (· + ·) a c) (List.zipWith (· + ·) b c) := by
  induction a generalizing b c with
  | nil =>
    cases b <;> cases c <;> simp_all [listLexLt]
  | cons x xs ih =>
    cases b with
    | nil => simp at hab
    | cons y ys =>
      cases c with
      | nil => simp at hbc
      | cons z zs =>
        simp only [List.zipWith_cons_cons, listLexLt] at hlt ⊢
        rcases hlt with hxy | ⟨rfl, hxs⟩
        · exact Or.inl (Nat.add_lt_add_right hxy z)
        · exact Or.inr ⟨rfl, ih (by simp_all) (by simp_all) hxs⟩

/-- An `n`-variate monomial represented as a length-`n` list of natural-number exponents. -/
structure Monomial (n : Nat) where
  exps : List Nat
  hlen : exps.length = n
  deriving DecidableEq, Repr

namespace Monomial

/-- Exponent of variable `i` in monomial `m`. -/
def get {n : Nat} (m : Monomial n) (i : Fin n) : Nat :=
  m.exps[i.val]'(by rw [m.hlen]; exact i.isLt)

/-- Construct a monomial from an exponent function `Fin n → Nat`. -/
def ofFn {n : Nat} (f : Fin n → Nat) : Monomial n :=
  ⟨List.ofFn f, List.length_ofFn⟩

@[simp]
theorem get_ofFn {n : Nat} (f : Fin n → Nat) (i : Fin n) :
    (Monomial.ofFn f).get i = f i := by
  unfold Monomial.get Monomial.ofFn
  simp [List.getElem_ofFn]

/-- Extensionality for `Monomial n`: equal at all variable indices implies equal. -/
theorem ext {n : Nat} {a b : Monomial n} (h : ∀ i : Fin n, a.get i = b.get i) : a = b := by
  cases a with | mk ea ha =>
  cases b with | mk eb hb =>
  congr
  apply List.ext_getElem (by omega)
  intro i hi₁ hi₂
  have hi := h ⟨i, by omega⟩
  simpa [Monomial.get] using hi

/-- The constant monomial `1` (all exponents zero). -/
def zero (n : Nat) : Monomial n :=
  ⟨List.replicate n 0, List.length_replicate⟩

/-- The single-variable monomial `x_i`. -/
def single (n : Nat) (i : Fin n) : Monomial n :=
  Monomial.ofFn (fun j => if j = i then 1 else 0)

/-- Monomial multiplication (componentwise addition of exponents). -/
def add {n : Nat} (a b : Monomial n) : Monomial n :=
  ⟨List.zipWith (· + ·) a.exps b.exps, by simp [a.hlen, b.hlen]⟩

@[simp]
theorem get_zero (n : Nat) (i : Fin n) : (Monomial.zero n).get i = 0 := by
  simp [Monomial.zero, Monomial.get]

@[simp]
theorem get_single (n : Nat) (i j : Fin n) :
    (Monomial.single n i).get j = if j = i then 1 else 0 := by
  simp [Monomial.single]

@[simp]
theorem get_add {n : Nat} (a b : Monomial n) (i : Fin n) :
    (a.add b).get i = a.get i + b.get i := by
  simp [Monomial.add, Monomial.get, List.getElem_zipWith]

theorem add_comm {n : Nat} (a b : Monomial n) : a.add b = b.add a := by
  apply Monomial.ext
  intro i
  simp [Nat.add_comm]

theorem add_assoc {n : Nat} (a b c : Monomial n) : (a.add b).add c = a.add (b.add c) := by
  apply Monomial.ext
  intro i
  simp [Nat.add_assoc]

theorem zero_add {n : Nat} (a : Monomial n) : (Monomial.zero n).add a = a := by
  apply Monomial.ext
  intro i
  simp

theorem add_zero {n : Nat} (a : Monomial n) : a.add (Monomial.zero n) = a := by
  apply Monomial.ext
  intro i
  simp

/-- Strict lexicographic monomial order on `Monomial n`. -/
def lt {n : Nat} (a b : Monomial n) : Prop :=
  listLexLt a.exps b.exps

instance instDecidableRelLt {n : Nat} : DecidableRel (@Monomial.lt n) :=
  fun a b => inferInstanceAs (Decidable (listLexLt a.exps b.exps))

theorem lt_irrefl {n : Nat} (a : Monomial n) : ¬ a.lt a :=
  listLexLt_irrefl a.exps

theorem lt_trans {n : Nat} {a b c : Monomial n} (hab : a.lt b) (hbc : b.lt c) : a.lt c :=
  listLexLt_trans hab hbc

theorem lt_trichotomy {n : Nat} (a b : Monomial n) : a.lt b ∨ a = b ∨ b.lt a := by
  rcases listLexLt_trichotomy a.exps b.exps with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr (Or.inl (by cases a; cases b; simp_all))
  · exact Or.inr (Or.inr hgt)

theorem add_lt_add_left {n : Nat} {a b : Monomial n} (c : Monomial n) (h : a.lt b) :
    (c.add a).lt (c.add b) :=
  listLexLt_zipWith_add_left (by rw [c.hlen, a.hlen]) (by rw [a.hlen, b.hlen]) h

theorem add_lt_add_right {n : Nat} {a b : Monomial n} (c : Monomial n) (h : a.lt b) :
    (a.add c).lt (b.add c) :=
  listLexLt_zipWith_add_right (by rw [a.hlen, b.hlen]) (by rw [b.hlen, c.hlen]) h

/-- Evaluate a monomial `m` at point `x : Fin n → Rat`: `∏ i, (x i) ^ (m.get i)`. -/
def eval {n : Nat} (m : Monomial n) (x : Fin n → Rat) : Rat :=
  ((List.finRange n).map (fun i => (x i) ^ (m.get i))).prod

theorem eval_zero (n : Nat) (x : Fin n → Rat) : (Monomial.zero n).eval x = 1 := by
  unfold Monomial.eval
  calc ((List.finRange n).map (fun i => (x i) ^ ((Monomial.zero n).get i))).prod
      = ((List.finRange n).map (fun _ => (1 : Rat))).prod := by
        apply rat_prod_map_congr
        intro i _
        simp [Rat.pow_zero]
    _ = 1 := rat_prod_map_one _

theorem eval_single (n : Nat) (i : Fin n) (x : Fin n → Rat) :
    (Monomial.single n i).eval x = x i := by
  unfold Monomial.eval
  calc ((List.finRange n).map (fun j => (x j) ^ ((Monomial.single n i).get j))).prod
      = ((List.finRange n).map (fun j => if j = i then x i else (1 : Rat))).prod := by
        apply rat_prod_map_congr
        intro j _
        by_cases hj : j = i
        · subst hj
          simp
        · simp [hj, Rat.pow_zero]
    _ = x i := rat_prod_map_ite_eq (List.finRange n) i (x i)
        (List.nodup_finRange n) (List.mem_finRange i)

theorem eval_add {n : Nat} (a b : Monomial n) (x : Fin n → Rat) :
    (a.add b).eval x = a.eval x * b.eval x := by
  unfold Monomial.eval
  calc ((List.finRange n).map (fun i => (x i) ^ ((a.add b).get i))).prod
      = ((List.finRange n).map (fun i => (x i) ^ (a.get i) * (x i) ^ (b.get i))).prod := by
        apply rat_prod_map_congr
        intro i _
        rw [get_add, rat_pow_add]
    _ = ((List.finRange n).map (fun i => (x i) ^ (a.get i))).prod *
          ((List.finRange n).map (fun i => (x i) ^ (b.get i))).prod :=
        rat_prod_map_mul _ _ _

end Monomial

/-! ## Internal Generic Canonical Sparse List Layer

Shared canonical operations and proofs for strictly sorted, nonzero `(K × Rat)`
association lists over any ordered additive key monoid `K`. Instantiated below
for `K = Nat` (`UniPoly`) and `K = Monomial n` (`MvPoly n`).
-/

namespace SparseAssoc

/-- Strict linear order on polynomial exponent keys. -/
class KeyOrder (K : Type) where
  decEq : DecidableEq K
  lt : K → K → Prop
  decLt : DecidableRel lt
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ {a b c}, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b, lt a b ∨ a = b ∨ lt b a

attribute [instance_reducible, instance] KeyOrder.decEq KeyOrder.decLt

/-- Commutative additive monoid on keys compatible with `KeyOrder.lt`. -/
class OrderedAddKey (K : Type) extends KeyOrder K where
  zero : K
  add : K → K → K
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_lt_add_left : ∀ {a b} c, lt a b → lt (add c a) (add c b)

theorem add_lt_add_right {K : Type} [OrderedAddKey K] {a b : K} (c : K)
    (h : KeyOrder.lt a b) : KeyOrder.lt (OrderedAddKey.add a c) (OrderedAddKey.add b c) := by
  rw [OrderedAddKey.add_comm a c, OrderedAddKey.add_comm b c]
  exact OrderedAddKey.add_lt_add_left c h

theorem add_lt_add {K : Type} [OrderedAddKey K] {a₁ a₂ b₁ b₂ : K}
    (ha : KeyOrder.lt a₁ a₂) (hb : KeyOrder.lt b₁ b₂) :
    KeyOrder.lt (OrderedAddKey.add a₁ b₁) (OrderedAddKey.add a₂ b₂) :=
  KeyOrder.lt_trans (add_lt_add_right b₁ ha) (OrderedAddKey.add_lt_add_left a₂ hb)

theorem add_left_cancel {K : Type} [OrderedAddKey K] {c a b : K}
    (h : OrderedAddKey.add c a = OrderedAddKey.add c b) : a = b := by
  rcases KeyOrder.lt_trichotomy a b with hlt | heq | hgt
  · exact absurd (h ▸ OrderedAddKey.add_lt_add_left c hlt) (KeyOrder.lt_irrefl _)
  · exact heq
  · exact absurd (h ▸ OrderedAddKey.add_lt_add_left c hgt) (KeyOrder.lt_irrefl _)

/-- Sortedness predicate for sparse term lists. -/
abbrev Sorted {K : Type} [KeyOrder K] (l : List (K × Rat)) : Prop :=
  l.Pairwise (fun a b => KeyOrder.lt a.1 b.1)

theorem sorted_cons {K : Type} [KeyOrder K] {a : K × Rat} {t : List (K × Rat)} :
    Sorted (a :: t) ↔ (∀ b ∈ t, KeyOrder.lt a.1 b.1) ∧ Sorted t :=
  List.pairwise_cons

/-- Nonzero-coefficient predicate for sparse term lists. -/
abbrev Nonzero {K : Type} (l : List (K × Rat)) : Prop :=
  ∀ p ∈ l, p.2 ≠ 0

/-- Coefficient lookup in an association list. -/
def lookup {K : Type} [DecidableEq K] : List (K × Rat) → K → Rat
  | [], _ => 0
  | (k', c) :: rest, k => if k' = k then c else lookup rest k

theorem lookup_nil {K : Type} [DecidableEq K] (k : K) : lookup ([] : List (K × Rat)) k = 0 := rfl

theorem lookup_eq_zero_of_forall_ne {K : Type} [DecidableEq K]
    {l : List (K × Rat)} {k : K} (h : ∀ p ∈ l, p.1 ≠ k) : lookup l k = 0 := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k', c⟩
    have hne : k' ≠ k := h (k', c) (List.mem_cons_self ..)
    simp [lookup, hne, ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

theorem lookup_eq_zero_of_lt_head {K : Type} [KeyOrder K]
    {k k' : K} {c : Rat} {rest : List (K × Rat)}
    (hs : Sorted ((k', c) :: rest)) (hlt : KeyOrder.lt k k') :
    lookup ((k', c) :: rest) k = 0 := by
  apply lookup_eq_zero_of_forall_ne
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hmem
  · exact fun heq => KeyOrder.lt_irrefl k (heq ▸ hlt)
  · rw [sorted_cons] at hs
    have hlt2 : KeyOrder.lt k p.1 := KeyOrder.lt_trans hlt (hs.1 p hmem)
    exact fun heq => KeyOrder.lt_irrefl k (heq ▸ hlt2)

theorem lookup_eq_zero_of_not_mem_support {K : Type} [DecidableEq K]
    {l : List (K × Rat)} {k : K} (h : k ∉ l.map Prod.fst) : lookup l k = 0 := by
  apply lookup_eq_zero_of_forall_ne
  intro p hp heq
  exact h (List.mem_map.mpr ⟨p, hp, heq⟩)

theorem support_nodup {K : Type} [KeyOrder K] {l : List (K × Rat)} (hs : Sorted l) :
    (l.map Prod.fst).Nodup :=
  pairwise_map_nodup hs Prod.fst (fun hlt heq => KeyOrder.lt_irrefl _ (heq ▸ hlt))

theorem nodup_of_sorted {K : Type} [KeyOrder K] {l : List (K × Rat)} (hs : Sorted l) :
    l.Nodup :=
  by
    have := pairwise_map_nodup hs id (fun hlt heq => KeyOrder.lt_irrefl _ (congrArg Prod.fst heq ▸ hlt))
    simpa using this

theorem mem_support_iff {K : Type} [KeyOrder K] {l : List (K × Rat)}
    (hs : Sorted l) (hnz : Nonzero l) (k : K) :
    k ∈ l.map Prod.fst ↔ lookup l k ≠ 0 := by
  induction l with
  | nil => simp [lookup]
  | cons p rest ih =>
    rcases p with ⟨k', c⟩
    rw [sorted_cons] at hs
    have hc : c ≠ 0 := hnz (k', c) (List.mem_cons_self ..)
    have hnz' : Nonzero rest := fun q hq => hnz q (List.mem_cons_of_mem _ hq)
    by_cases heq : k' = k
    · subst heq
      simp [lookup, hc]
    · have hne : k ≠ k' := Ne.symm heq
      simp [lookup, heq, hne, ih hs.2 hnz']

theorem lookup_mem_of_sorted {K : Type} [KeyOrder K] {l : List (K × Rat)}
    (hs : Sorted l) {k : K} {c : Rat} (hmem : (k, c) ∈ l) : lookup l k = c := by
  induction l with
  | nil => cases hmem
  | cons p rest ih =>
    rcases p with ⟨k', c'⟩
    rw [sorted_cons] at hs
    rcases List.mem_cons.mp hmem with hhead | htail
    · cases hhead
      simp [lookup]
    · have hlt : KeyOrder.lt k' k := hs.1 (k, c) htail
      have hne : k' ≠ k := fun heq => KeyOrder.lt_irrefl k (heq ▸ hlt)
      simp [lookup, hne, ih hs.2 htail]

theorem ext {K : Type} [KeyOrder K] {l₁ l₂ : List (K × Rat)}
    (hs₁ : Sorted l₁) (hnz₁ : Nonzero l₁)
    (hs₂ : Sorted l₂) (hnz₂ : Nonzero l₂)
    (h : ∀ k, lookup l₁ k = lookup l₂ k) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons p t₂ =>
      rcases p with ⟨k₂, c₂⟩
      have hk := h k₂
      simp [lookup] at hk
      exact absurd hk.symm (hnz₂ (k₂, c₂) (List.mem_cons_self ..))
  | cons p₁ t₁ ih =>
    rcases p₁ with ⟨k₁, c₁⟩
    cases l₂ with
    | nil =>
      have hk := h k₁
      simp [lookup] at hk
      exact absurd hk (hnz₁ (k₁, c₁) (List.mem_cons_self ..))
    | cons p₂ t₂ =>
      rcases p₂ with ⟨k₂, c₂⟩
      rcases KeyOrder.lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · have hk := h k₁
        rw [lookup_eq_zero_of_lt_head hs₂ hlt] at hk
        simp [lookup] at hk
        exact absurd hk (hnz₁ (k₁, c₁) (List.mem_cons_self ..))
      · have hc : c₁ = c₂ := by
          have hk := h k₁
          simp [lookup] at hk
          exact hk
        subst hc
        rw [sorted_cons] at hs₁ hs₂
        congr 1
        apply ih hs₁.2 (fun q hq => hnz₁ q (List.mem_cons_of_mem _ hq))
          hs₂.2 (fun q hq => hnz₂ q (List.mem_cons_of_mem _ hq))
        intro k
        by_cases hk : k₁ = k
        · subst hk
          have ht₁ : lookup t₁ k₁ = 0 :=
            lookup_eq_zero_of_forall_ne (fun q hq heq =>
              KeyOrder.lt_irrefl k₁ (heq ▸ hs₁.1 q hq))
          have ht₂ : lookup t₂ k₁ = 0 :=
            lookup_eq_zero_of_forall_ne (fun q hq heq =>
              KeyOrder.lt_irrefl k₁ (heq ▸ hs₂.1 q hq))
          rw [ht₁, ht₂]
        · have heq := h k
          simp [lookup, hk] at heq
          exact heq
      · have hk := h k₂
        rw [lookup_eq_zero_of_lt_head hs₁ hgt] at hk
        simp [lookup] at hk
        exact absurd hk.symm (hnz₂ (k₂, c₂) (List.mem_cons_self ..))

/-- Singleton canonical sparse list. -/
def singleton {K : Type} (k : K) (c : Rat) : List (K × Rat) :=
  if c = 0 then [] else [(k, c)]

theorem sorted_singleton {K : Type} [KeyOrder K] (k : K) (c : Rat) :
    Sorted (singleton k c) := by
  unfold singleton
  split <;> simp

theorem nonzero_singleton {K : Type} (k : K) (c : Rat) :
    Nonzero (singleton k c) := by
  unfold singleton
  split
  · intro _ h; cases h
  · intro p hp
    simp at hp
    subst hp
    assumption

theorem lookup_singleton {K : Type} [DecidableEq K] (k k' : K) (c : Rat) :
    lookup (singleton k c) k' = if k = k' then c else 0 := by
  unfold singleton
  split
  · rename_i hc
    subst hc
    simp [lookup]
  · simp [lookup]

/-- Scalar multiplication on a sparse list. -/
def scaleList {K : Type} (c : Rat) (l : List (K × Rat)) : List (K × Rat) :=
  if c = 0 then [] else l.map (fun p => (p.1, c * p.2))

theorem sorted_scaleList {K : Type} [KeyOrder K] (c : Rat) {l : List (K × Rat)}
    (hs : Sorted l) : Sorted (scaleList c l) := by
  unfold scaleList
  split
  · simp
  · exact List.pairwise_map.mpr hs

theorem nonzero_scaleList {K : Type} (c : Rat) {l : List (K × Rat)}
    (hnz : Nonzero l) : Nonzero (scaleList c l) := by
  unfold scaleList
  split
  · intro _ h; cases h
  · rename_i hc
    intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    intro hmul
    rcases Rat.mul_eq_zero.mp hmul with rfl | hq0
    · exact hc rfl
    · exact hnz q hq hq0

theorem lookup_scaleList {K : Type} [DecidableEq K] (c : Rat) (l : List (K × Rat)) (k : K) :
    lookup (scaleList c l) k = c * lookup l k := by
  unfold scaleList
  split
  · rename_i hc
    subst hc
    simp [lookup, Rat.zero_mul]
  · induction l with
    | nil => simp [lookup, Rat.mul_zero]
    | cons p rest ih =>
      rcases p with ⟨k', v⟩
      by_cases heq : k' = k <;> simp [lookup, heq, ih]

theorem length_scaleList_le {K : Type} (c : Rat) (l : List (K × Rat)) :
    (scaleList c l).length ≤ l.length := by
  unfold scaleList
  split <;> simp

theorem support_scaleList_subset {K : Type} (c : Rat) (l : List (K × Rat)) :
    ∀ k ∈ (scaleList c l).map Prod.fst, k ∈ l.map Prod.fst := by
  unfold scaleList
  split
  · intro _ h; cases h
  · intro k hk
    rcases List.mem_map.mp hk with ⟨p, hp, rfl⟩
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact List.mem_map.mpr ⟨q, hq, rfl⟩

/-- Negation on a sparse list. -/
def negList {K : Type} (l : List (K × Rat)) : List (K × Rat) :=
  l.map (fun p => (p.1, -p.2))

theorem sorted_negList {K : Type} [KeyOrder K] {l : List (K × Rat)}
    (hs : Sorted l) : Sorted (negList l) :=
  List.pairwise_map.mpr hs

theorem nonzero_negList {K : Type} {l : List (K × Rat)}
    (hnz : Nonzero l) : Nonzero (negList l) := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
  intro hneg
  apply hnz q hq
  grind

theorem lookup_negList {K : Type} [DecidableEq K] (l : List (K × Rat)) (k : K) :
    lookup (negList l) k = -(lookup l k) := by
  induction l with
  | nil => simp [negList, lookup]
  | cons p rest ih =>
    rcases p with ⟨k', v⟩
    by_cases heq : k' = k
    · simp [negList, lookup, heq]
    · simp only [negList, List.map_cons, lookup, heq, ↓reduceIte]
      exact ih

theorem length_negList {K : Type} (l : List (K × Rat)) : (negList l).length = l.length := by
  simp [negList]

theorem support_negList {K : Type} (l : List (K × Rat)) :
    (negList l).map Prod.fst = l.map Prod.fst := by
  simp [negList, List.map_map]

/-- Sorted merge addition of two canonical sparse lists, dropping zero cancellations. -/
def mergeAdd {K : Type} [KeyOrder K] : List (K × Rat) → List (K × Rat) → List (K × Rat)
  | [], l₂ => l₂
  | l₁, [] => l₁
  | (k₁, c₁) :: t₁, (k₂, c₂) :: t₂ =>
    if KeyOrder.lt k₁ k₂ then
      (k₁, c₁) :: mergeAdd t₁ ((k₂, c₂) :: t₂)
    else if KeyOrder.lt k₂ k₁ then
      (k₂, c₂) :: mergeAdd ((k₁, c₁) :: t₁) t₂
    else
      if c₁ + c₂ = 0 then mergeAdd t₁ t₂ else (k₁, c₁ + c₂) :: mergeAdd t₁ t₂

@[simp]
theorem mergeAdd_nil_left {K : Type} [KeyOrder K] (l : List (K × Rat)) :
    mergeAdd [] l = l := by
  simp [mergeAdd]

@[simp]
theorem mergeAdd_nil_right {K : Type} [KeyOrder K] (l : List (K × Rat)) :
    mergeAdd l [] = l := by
  cases l <;> simp [mergeAdd]

theorem mem_mergeAdd_fst {K : Type} [KeyOrder K] (l₁ l₂ : List (K × Rat)) :
    ∀ p ∈ mergeAdd l₁ l₂, p.1 ∈ l₁.map Prod.fst ∨ p.1 ∈ l₂.map Prod.fst := by
  induction l₁, l₂ using mergeAdd.induct with
  | case1 l₂ =>
    intro p hp
    rw [mergeAdd_nil_left] at hp
    exact Or.inr (List.mem_map.mpr ⟨p, hp, rfl⟩)
  | case2 l₁ _ =>
    intro p hp
    rw [mergeAdd_nil_right] at hp
    exact Or.inl (List.mem_map.mpr ⟨p, hp, rfl⟩)
  | case3 k₁ c₁ t₁ k₂ c₂ t₂ hlt ih =>
    intro p hp
    simp only [mergeAdd, hlt, ↓reduceIte] at hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact Or.inl (by simp)
    · rcases ih p hp' with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem _ h1)
      · exact Or.inr h2
  | case4 k₁ c₁ t₁ k₂ c₂ t₂ hnotlt hgt ih =>
    intro p hp
    simp only [mergeAdd, hnotlt, hgt, ↓reduceIte] at hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact Or.inr (by simp)
    · rcases ih p hp' with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (List.mem_cons_of_mem _ h2)
  | case5 k₁ c₁ t₁ k₂ c₂ t₂ hnotlt hnotgt hc ih =>
    intro p hp
    simp only [mergeAdd, hnotlt, hnotgt, hc, ↓reduceIte] at hp
    rcases ih p hp with h1 | h2
    · exact Or.inl (List.mem_cons_of_mem _ h1)
    · exact Or.inr (List.mem_cons_of_mem _ h2)
  | case6 k₁ c₁ t₁ k₂ c₂ t₂ hnotlt hnotgt hc ih =>
    intro p hp
    simp only [mergeAdd, hnotlt, hnotgt, hc, ↓reduceIte] at hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact Or.inl (by simp)
    · rcases ih p hp' with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem _ h1)
      · exact Or.inr (List.mem_cons_of_mem _ h2)

theorem support_mergeAdd_subset {K : Type} [KeyOrder K] (l₁ l₂ : List (K × Rat)) :
    ∀ k ∈ (mergeAdd l₁ l₂).map Prod.fst, k ∈ l₁.map Prod.fst ∨ k ∈ l₂.map Prod.fst := by
  intro k hk
  rcases List.mem_map.mp hk with ⟨p, hp, rfl⟩
  exact mem_mergeAdd_fst l₁ l₂ p hp

theorem sorted_mergeAdd {K : Type} [KeyOrder K] {l₁ l₂ : List (K × Rat)}
    (hs₁ : Sorted l₁) (hs₂ : Sorted l₂) : Sorted (mergeAdd l₁ l₂) := by
  induction l₁, l₂ using mergeAdd.induct with
  | case1 l₂ => rw [mergeAdd_nil_left]; exact hs₂
  | case2 l₁ _ => rw [mergeAdd_nil_right]; exact hs₁
  | case3 k₁ c₁ t₁ k₂ c₂ t₂ hlt ih =>
    simp only [mergeAdd, hlt, ↓reduceIte]
    rw [sorted_cons] at hs₁ ⊢
    refine ⟨?_, ih hs₁.2 hs₂⟩
    intro p hp
    rcases mem_mergeAdd_fst t₁ ((k₂, c₂) :: t₂) p hp with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨q, hq, hqeq⟩
      rw [← hqeq]
      exact hs₁.1 q hq
    · rcases List.mem_map.mp h2 with ⟨q, hq, hqeq⟩
      rw [← hqeq]
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hlt
      · rw [sorted_cons] at hs₂
        exact KeyOrder.lt_trans hlt (hs₂.1 q hq')
  | case4 k₁ c₁ t₁ k₂ c₂ t₂ hnotlt hgt ih =>
    simp only [mergeAdd, hnotlt, hgt, ↓reduceIte]
    rw [sorted_cons] at hs₂ ⊢
    refine ⟨?_, ih hs₁ hs₂.2⟩
    intro p hp
    rcases mem_mergeAdd_fst ((k₁, c₁) :: t₁) t₂ p hp with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨q, hq, hqeq⟩
      rw [← hqeq]
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hgt
      · rw [sorted_cons] at hs₁
        exact KeyOrder.lt_trans hgt (hs₁.1 q hq')
    · rcases List.mem_map.mp h2 with ⟨q, hq, hqeq⟩
      rw [← hqeq]
      exact hs₂.1 q hq
  | case5 k₁ c₁ t₁ k₂ c₂ t₂ hnotlt hnotgt hc ih =>
    simp only [mergeAdd, hnotlt, hnotgt, hc, ↓reduceIte]
    rw [sorted_cons] at hs₁ hs₂
    exact ih hs₁.2 hs₂.2
  | case6 k₁ c₁ t₁ k₂ c₂ t₂ hnotlt hnotgt hc ih =>
    simp only [mergeAdd, hnotlt, hnotgt, hc, ↓reduceIte]
    have hkeq : k₁ = k₂ := by
      rcases KeyOrder.lt_trichotomy k₁ k₂ with h | h | h
      · exact absurd h hnotlt
      · exact h
      · exact absurd h hnotgt
    subst hkeq
    rw [sorted_cons] at hs₁ hs₂ ⊢
    refine ⟨?_, ih hs₁.2 hs₂.2⟩
    intro p hp
    rcases mem_mergeAdd_fst t₁ t₂ p hp with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨q, hq, hqeq⟩
      rw [← hqeq]
      exact hs₁.1 q hq
    · rcases List.mem_map.mp h2 with ⟨q, hq, hqeq⟩
      rw [← hqeq]
      exact hs₂.1 q hq

theorem nonzero_mergeAdd {K : Type} [KeyOrder K] {l₁ l₂ : List (K × Rat)}
    (hnz₁ : Nonzero l₁) (hnz₂ : Nonzero l₂) : Nonzero (mergeAdd l₁ l₂) := by
  induction l₁, l₂ using mergeAdd.induct with
  | case1 l₂ => rw [mergeAdd_nil_left]; exact hnz₂
  | case2 l₁ _ => rw [mergeAdd_nil_right]; exact hnz₁
  | case3 k₁ c₁ t₁ k₂ c₂ t₂ hlt ih =>
    simp only [mergeAdd, hlt, ↓reduceIte]
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hnz₁ (k₁, c₁) (List.mem_cons_self ..)
    · exact ih (fun q hq => hnz₁ q (List.mem_cons_of_mem _ hq)) hnz₂ p hp'
  | case4 k₁ c₁ t₁ k₂ c₂ t₂ hnotlt hgt ih =>
    simp only [mergeAdd, hnotlt, hgt, ↓reduceIte]
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hnz₂ (k₂, c₂) (List.mem_cons_self ..)
    · exact ih hnz₁ (fun q hq => hnz₂ q (List.mem_cons_of_mem _ hq)) p hp'
  | case5 k₁ c₁ t₁ k₂ c₂ t₂ hnotlt hnotgt hc ih =>
    simp only [mergeAdd, hnotlt, hnotgt, hc, ↓reduceIte]
    exact ih (fun q hq => hnz₁ q (List.mem_cons_of_mem _ hq))
      (fun q hq => hnz₂ q (List.mem_cons_of_mem _ hq))
  | case6 k₁ c₁ t₁ k₂ c₂ t₂ hnotlt hnotgt hc ih =>
    simp only [mergeAdd, hnotlt, hnotgt, hc, ↓reduceIte]
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hc
    · exact ih (fun q hq => hnz₁ q (List.mem_cons_of_mem _ hq))
        (fun q hq => hnz₂ q (List.mem_cons_of_mem _ hq)) p hp'

theorem lookup_mergeAdd {K : Type} [KeyOrder K] {l₁ l₂ : List (K × Rat)}
    (hs₁ : Sorted l₁) (hs₂ : Sorted l₂) (k : K) :
    lookup (mergeAdd l₁ l₂) k = lookup l₁ k + lookup l₂ k := by
  induction l₁, l₂ using mergeAdd.induct with
  | case1 l₂ => simp [lookup, Rat.zero_add]
  | case2 l₁ _ => simp [lookup, Rat.add_zero]
  | case3 k₁ c₁ t₁ k₂ c₂ t₂ hlt ih =>
    simp only [mergeAdd, hlt, ↓reduceIte]
    rw [sorted_cons] at hs₁
    by_cases hk : k₁ = k
    · subst hk
      rw [lookup_eq_zero_of_lt_head hs₂ hlt]
      simp [lookup, Rat.add_zero]
    · simp only [lookup, hk, ↓reduceIte]
      exact ih hs₁.2 hs₂
  | case4 k₁ c₁ t₁ k₂ c₂ t₂ hnotlt hgt ih =>
    simp only [mergeAdd, hnotlt, hgt, ↓reduceIte]
    rw [sorted_cons] at hs₂
    by_cases hk : k₂ = k
    · subst hk
      rw [lookup_eq_zero_of_lt_head hs₁ hgt]
      simp [lookup, Rat.zero_add]
    · simp only [lookup, hk, ↓reduceIte]
      exact ih hs₁ hs₂.2
  | case5 k₁ c₁ t₁ k₂ c₂ t₂ hnotlt hnotgt hc ih =>
    simp only [mergeAdd, hnotlt, hnotgt, hc, ↓reduceIte]
    have hkeq : k₁ = k₂ := by
      rcases KeyOrder.lt_trichotomy k₁ k₂ with h | h | h
      · exact absurd h hnotlt
      · exact h
      · exact absurd h hnotgt
    subst hkeq
    rw [sorted_cons] at hs₁ hs₂
    by_cases hk : k₁ = k
    · subst hk
      have ht₁ : lookup t₁ k₁ = 0 :=
        lookup_eq_zero_of_forall_ne (fun q hq heq => KeyOrder.lt_irrefl k₁ (heq ▸ hs₁.1 q hq))
      have ht₂ : lookup t₂ k₁ = 0 :=
        lookup_eq_zero_of_forall_ne (fun q hq heq => KeyOrder.lt_irrefl k₁ (heq ▸ hs₂.1 q hq))
      rw [ih hs₁.2 hs₂.2, ht₁, ht₂, Rat.add_zero]
      simp [lookup, hc]
    · simp only [lookup, hk, ↓reduceIte]
      exact ih hs₁.2 hs₂.2
  | case6 k₁ c₁ t₁ k₂ c₂ t₂ hnotlt hnotgt hc ih =>
    simp only [mergeAdd, hnotlt, hnotgt, hc, ↓reduceIte]
    have hkeq : k₁ = k₂ := by
      rcases KeyOrder.lt_trichotomy k₁ k₂ with h | h | h
      · exact absurd h hnotlt
      · exact h
      · exact absurd h hnotgt
    subst hkeq
    rw [sorted_cons] at hs₁ hs₂
    by_cases hk : k₁ = k
    · subst hk
      simp [lookup]
    · simp only [lookup, hk, ↓reduceIte]
      exact ih hs₁.2 hs₂.2

theorem length_mergeAdd_le {K : Type} [KeyOrder K] (l₁ l₂ : List (K × Rat)) :
    (mergeAdd l₁ l₂).length ≤ l₁.length + l₂.length := by
  induction l₁, l₂ using mergeAdd.induct with
  | case1 l₂ => simp
  | case2 l₁ _ => simp
  | case3 k₁ c₁ t₁ k₂ c₂ t₂ hlt ih =>
    simp only [mergeAdd, hlt, ↓reduceIte, List.length_cons] at ih ⊢
    omega
  | case4 k₁ c₁ t₁ k₂ c₂ t₂ hnotlt hgt ih =>
    simp only [mergeAdd, hnotlt, hgt, ↓reduceIte, List.length_cons] at ih ⊢
    omega
  | case5 k₁ c₁ t₁ k₂ c₂ t₂ hnotlt hnotgt hc ih =>
    simp only [mergeAdd, hnotlt, hnotgt, hc, ↓reduceIte, List.length_cons] at ih ⊢
    omega
  | case6 k₁ c₁ t₁ k₂ c₂ t₂ hnotlt hnotgt hc ih =>
    simp only [mergeAdd, hnotlt, hnotgt, hc, ↓reduceIte, List.length_cons] at ih ⊢
    omega

/-- Evaluation of a sparse list given a key evaluator `ev : K → Rat`. -/
def evalList {K : Type} (ev : K → Rat) (l : List (K × Rat)) : Rat :=
  (l.map (fun p => p.2 * ev p.1)).sum

theorem evalList_nil {K : Type} (ev : K → Rat) : evalList ev [] = 0 := rfl

theorem evalList_singleton {K : Type} (ev : K → Rat) (k : K) (c : Rat) :
    evalList ev (singleton k c) = c * ev k := by
  unfold singleton evalList
  split
  · rename_i hc
    subst hc
    simp [Rat.zero_mul]
  · simp [Rat.add_zero]

theorem evalList_scaleList {K : Type} (ev : K → Rat) (c : Rat) (l : List (K × Rat)) :
    evalList ev (scaleList c l) = c * evalList ev l := by
  unfold scaleList evalList
  split
  · rename_i hc
    subst hc
    simp [Rat.zero_mul]
  · rw [List.map_map]
    calc (l.map (fun p => (c * p.2) * ev p.1)).sum
        = (l.map (fun p => c * (p.2 * ev p.1))).sum := by
          apply rat_sum_map_congr; intro p _; exact Rat.mul_assoc c p.2 (ev p.1)
      _ = c * (l.map (fun p => p.2 * ev p.1)).sum :=
          rat_sum_map_mul_left c l (fun p => p.2 * ev p.1)

theorem evalList_negList {K : Type} (ev : K → Rat) (l : List (K × Rat)) :
    evalList ev (negList l) = -(evalList ev l) := by
  unfold negList evalList
  rw [List.map_map]
  calc (l.map (fun p => (-p.2) * ev p.1)).sum
      = (l.map (fun p => -(p.2 * ev p.1))).sum := by
        apply rat_sum_map_congr; intro p _; exact Rat.neg_mul p.2 (ev p.1)
    _ = -((l.map (fun p => p.2 * ev p.1)).sum) :=
        rat_sum_map_neg l (fun p => p.2 * ev p.1)

theorem evalList_mergeAdd {K : Type} [KeyOrder K] (ev : K → Rat) (l₁ l₂ : List (K × Rat)) :
    evalList ev (mergeAdd l₁ l₂) = evalList ev l₁ + evalList ev l₂ := by
  induction l₁, l₂ using mergeAdd.induct with
  | case1 l₂ => simp [evalList, Rat.zero_add]
  | case2 l₁ _ => simp [evalList, Rat.add_zero]
  | case3 k₁ c₁ t₁ k₂ c₂ t₂ hlt ih =>
    simp only [mergeAdd, hlt, ↓reduceIte, evalList, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    grind
  | case4 k₁ c₁ t₁ k₂ c₂ t₂ hnotlt hgt ih =>
    simp only [mergeAdd, hnotlt, hgt, ↓reduceIte, evalList, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    grind
  | case5 k₁ c₁ t₁ k₂ c₂ t₂ hnotlt hnotgt hc ih =>
    have hkeq : k₁ = k₂ := by
      rcases KeyOrder.lt_trichotomy k₁ k₂ with h | h | h
      · exact absurd h hnotlt
      · exact h
      · exact absurd h hnotgt
    subst hkeq
    simp only [mergeAdd, hnotlt, hc, ↓reduceIte, evalList, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    have hzero : c₁ * ev k₁ + c₂ * ev k₁ = 0 := by
      rw [← Rat.add_mul, hc, Rat.zero_mul]
    grind
  | case6 k₁ c₁ t₁ k₂ c₂ t₂ hnotlt hnotgt hc ih =>
    have hkeq : k₁ = k₂ := by
      rcases KeyOrder.lt_trichotomy k₁ k₂ with h | h | h
      · exact absurd h hnotlt
      · exact h
      · exact absurd h hnotgt
    subst hkeq
    simp only [mergeAdd, hnotlt, hc, ↓reduceIte, evalList, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    grind

/-- Normalize an arbitrary list of `(key, coeff)` pairs into a canonical sparse list. -/
def ofTermsList {K : Type} [KeyOrder K] : List (K × Rat) → List (K × Rat)
  | [] => []
  | (k, c) :: rest => mergeAdd (singleton k c) (ofTermsList rest)

theorem sorted_ofTermsList {K : Type} [KeyOrder K] (ts : List (K × Rat)) :
    Sorted (ofTermsList ts) := by
  induction ts with
  | nil => simp [ofTermsList]
  | cons p rest ih =>
    rcases p with ⟨k, c⟩
    exact sorted_mergeAdd (sorted_singleton k c) ih

theorem nonzero_ofTermsList {K : Type} [KeyOrder K] (ts : List (K × Rat)) :
    Nonzero (ofTermsList ts) := by
  induction ts with
  | nil => intro _ h; cases h
  | cons p rest ih =>
    rcases p with ⟨k, c⟩
    exact nonzero_mergeAdd (nonzero_singleton k c) ih

theorem lookup_ofTermsList {K : Type} [KeyOrder K] (ts : List (K × Rat)) (k : K) :
    lookup (ofTermsList ts) k = (ts.map (fun p => if p.1 = k then p.2 else 0)).sum := by
  induction ts with
  | nil => simp [ofTermsList, lookup]
  | cons p rest ih =>
    rcases p with ⟨k', c⟩
    simp only [ofTermsList, List.map_cons, List.sum_cons]
    rw [lookup_mergeAdd (sorted_singleton k' c) (sorted_ofTermsList rest),
      lookup_singleton, ih]

theorem evalList_ofTermsList {K : Type} [KeyOrder K] (ev : K → Rat) (ts : List (K × Rat)) :
    evalList ev (ofTermsList ts) = (ts.map (fun p => p.2 * ev p.1)).sum := by
  induction ts with
  | nil => simp [ofTermsList, evalList]
  | cons p rest ih =>
    rcases p with ⟨k, c⟩
    simp only [ofTermsList, List.map_cons, List.sum_cons]
    rw [evalList_mergeAdd, evalList_singleton, ih]

/-- Multiply a canonical sparse list by a single term `(k, c)`. -/
def mulTerm {K : Type} [OrderedAddKey K] (k : K) (c : Rat) (l : List (K × Rat)) :
    List (K × Rat) :=
  if c = 0 then [] else l.map (fun p => (OrderedAddKey.add k p.1, c * p.2))

theorem sorted_mulTerm {K : Type} [OrderedAddKey K] (k : K) (c : Rat)
    {l : List (K × Rat)} (hs : Sorted l) : Sorted (mulTerm k c l) := by
  unfold mulTerm
  split
  · simp
  · rw [Sorted, List.pairwise_map]
    exact hs.imp (fun hlt => OrderedAddKey.add_lt_add_left k hlt)

theorem nonzero_mulTerm {K : Type} [OrderedAddKey K] (k : K) (c : Rat)
    {l : List (K × Rat)} (hnz : Nonzero l) : Nonzero (mulTerm k c l) := by
  unfold mulTerm
  split
  · intro _ h; cases h
  · rename_i hc
    intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    intro hmul
    rcases Rat.mul_eq_zero.mp hmul with rfl | hq0
    · exact hc rfl
    · exact hnz q hq hq0

theorem length_mulTerm_le {K : Type} [OrderedAddKey K] (k : K) (c : Rat) (l : List (K × Rat)) :
    (mulTerm k c l).length ≤ l.length := by
  unfold mulTerm
  split <;> simp

theorem support_mulTerm_subset {K : Type} [OrderedAddKey K] (k : K) (c : Rat)
    (l : List (K × Rat)) :
    ∀ m ∈ (mulTerm k c l).map Prod.fst, ∃ b ∈ l.map Prod.fst, m = OrderedAddKey.add k b := by
  unfold mulTerm
  split
  · intro _ h; cases h
  · intro m hm
    rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact ⟨q.1, List.mem_map.mpr ⟨q, hq, rfl⟩, rfl⟩

theorem lookup_mulTerm {K : Type} [OrderedAddKey K] (k : K) (c : Rat)
    {l : List (K × Rat)} (hs : Sorted l) (m : K) :
    lookup (mulTerm k c l) m =
      (l.map (fun p => if OrderedAddKey.add k p.1 = m then c * p.2 else 0)).sum := by
  unfold mulTerm
  split
  · rename_i hc
    subst hc
    simp only [lookup]
    symm
    apply rat_sum_map_eq_zero
    intro p _
    split <;> simp [Rat.zero_mul]
  · induction l with
    | nil => simp [lookup]
    | cons p rest ih =>
      rcases p with ⟨b, cb⟩
      rw [sorted_cons] at hs
      simp only [List.map_cons, List.sum_cons, lookup]
      by_cases heq : OrderedAddKey.add k b = m
      · simp only [heq, ↓reduceIte]
        have htail : (rest.map (fun q => if OrderedAddKey.add k q.1 = m then c * q.2 else 0)).sum = 0 := by
          apply rat_sum_map_eq_zero
          intro q hq
          have hlt : KeyOrder.lt (OrderedAddKey.add k b) (OrderedAddKey.add k q.1) :=
            OrderedAddKey.add_lt_add_left k (hs.1 q hq)
          have hne : OrderedAddKey.add k q.1 ≠ m := by
            intro hqeq
            rw [heq, hqeq] at hlt
            exact KeyOrder.lt_irrefl m hlt
          simp [hne]
        rw [htail, Rat.add_zero]
      · simp only [heq, ↓reduceIte, Rat.zero_add]
        exact ih hs.2

theorem evalList_mulTerm {K : Type} [OrderedAddKey K] (ev : K → Rat)
    (hev_add : ∀ a b, ev (OrderedAddKey.add a b) = ev a * ev b)
    (k : K) (c : Rat) (l : List (K × Rat)) :
    evalList ev (mulTerm k c l) = (c * ev k) * evalList ev l := by
  unfold mulTerm evalList
  split
  · rename_i hc
    subst hc
    simp [Rat.zero_mul]
  · rw [List.map_map]
    calc (l.map (fun p => (c * p.2) * ev (OrderedAddKey.add k p.1))).sum
        = (l.map (fun p => (c * ev k) * (p.2 * ev p.1))).sum := by
          apply rat_sum_map_congr
          intro p _
          rw [hev_add]
          grind
      _ = (c * ev k) * (l.map (fun p => p.2 * ev p.1)).sum :=
          rat_sum_map_mul_left (c * ev k) l (fun p => p.2 * ev p.1)

theorem mulTerm_mulTerm {K : Type} [OrderedAddKey K]
    (a b : K) (ca cb : Rat) (l : List (K × Rat)) :
    mulTerm a ca (mulTerm b cb l) = mulTerm (OrderedAddKey.add a b) (ca * cb) l := by
  unfold mulTerm
  by_cases hca : ca = 0
  · subst hca; simp [Rat.zero_mul]
  · by_cases hcb : cb = 0
    · subst hcb; simp [Rat.mul_zero]
    · have hmul : ca * cb ≠ 0 := by
        intro h
        rcases Rat.mul_eq_zero.mp h with rfl | rfl <;> contradiction
      simp only [hca, hcb, hmul, ↓reduceIte, List.map_map]
      apply List.map_congr_left
      intro p _
      simp [OrderedAddKey.add_assoc, Rat.mul_assoc]

theorem mulTerm_mergeAdd {K : Type} [OrderedAddKey K]
    (k : K) (c : Rat) (l₁ l₂ : List (K × Rat)) :
    mulTerm k c (mergeAdd l₁ l₂) = mergeAdd (mulTerm k c l₁) (mulTerm k c l₂) := by
  by_cases hc : c = 0
  · subst hc; simp [mulTerm]
  · induction l₁, l₂ using mergeAdd.induct with
    | case1 l₂ => simp [mulTerm, hc]
    | case2 l₁ _ => simp [mulTerm, hc]
    | case3 k₁ c₁ t₁ k₂ c₂ t₂ hlt ih =>
      have hlt' : KeyOrder.lt (OrderedAddKey.add k k₁) (OrderedAddKey.add k k₂) :=
        OrderedAddKey.add_lt_add_left k hlt
      simp only [mergeAdd, hlt, ↓reduceIte]
      simp only [mulTerm, hc, ↓reduceIte, List.map_cons, mergeAdd, hlt']
      congr 1
      simpa [mulTerm, hc] using ih
    | case4 k₁ c₁ t₁ k₂ c₂ t₂ hnotlt hgt ih =>
      have hgt' : KeyOrder.lt (OrderedAddKey.add k k₂) (OrderedAddKey.add k k₁) :=
        OrderedAddKey.add_lt_add_left k hgt
      have hnotlt' : ¬ KeyOrder.lt (OrderedAddKey.add k k₁) (OrderedAddKey.add k k₂) :=
        fun h => KeyOrder.lt_irrefl _ (KeyOrder.lt_trans h hgt')
      simp only [mergeAdd, hnotlt, hgt, ↓reduceIte]
      simp only [mulTerm, hc, ↓reduceIte, List.map_cons, mergeAdd, hnotlt', hgt']
      congr 1
      simpa [mulTerm, hc] using ih
    | case5 k₁ c₁ t₁ k₂ c₂ t₂ hnotlt hnotgt hsum ih =>
      have hkeq : k₁ = k₂ := by
        rcases KeyOrder.lt_trichotomy k₁ k₂ with h | h | h
        · exact absurd h hnotlt
        · exact h
        · exact absurd h hnotgt
      subst hkeq
      have hsum' : c * c₁ + c * c₂ = 0 := by rw [← Rat.mul_add, hsum, Rat.mul_zero]
      simp only [mergeAdd, hnotlt, hsum, ↓reduceIte]
      simp only [mulTerm, hc, ↓reduceIte, List.map_cons, mergeAdd, KeyOrder.lt_irrefl, hsum']
      simpa [mulTerm, hc] using ih
    | case6 k₁ c₁ t₁ k₂ c₂ t₂ hnotlt hnotgt hsum ih =>
      have hkeq : k₁ = k₂ := by
        rcases KeyOrder.lt_trichotomy k₁ k₂ with h | h | h
        · exact absurd h hnotlt
        · exact h
        · exact absurd h hnotgt
      subst hkeq
      have hsum' : c * c₁ + c * c₂ ≠ 0 := by
        rw [← Rat.mul_add]
        intro h
        rcases Rat.mul_eq_zero.mp h with rfl | h0
        · exact hc rfl
        · exact hsum h0
      simp only [mergeAdd, hnotlt, hsum, ↓reduceIte]
      simp only [mulTerm, hc, ↓reduceIte, List.map_cons, mergeAdd, KeyOrder.lt_irrefl, hsum']
      congr 1
      · simp [Rat.mul_add]
      · simpa [mulTerm, hc] using ih

/-- Multiplication of two canonical sparse lists. -/
def mulList {K : Type} [OrderedAddKey K] :
    List (K × Rat) → List (K × Rat) → List (K × Rat)
  | [], _ => []
  | (k, c) :: t, l₂ => mergeAdd (mulTerm k c l₂) (mulList t l₂)

theorem sorted_mulList {K : Type} [OrderedAddKey K] (l₁ : List (K × Rat))
    {l₂ : List (K × Rat)} (hs₂ : Sorted l₂) : Sorted (mulList l₁ l₂) := by
  induction l₁ with
  | nil => simp [mulList]
  | cons p t ih =>
    rcases p with ⟨k, c⟩
    exact sorted_mergeAdd (sorted_mulTerm k c hs₂) ih

theorem nonzero_mulList {K : Type} [OrderedAddKey K] (l₁ : List (K × Rat))
    {l₂ : List (K × Rat)} (hnz₂ : Nonzero l₂) : Nonzero (mulList l₁ l₂) := by
  induction l₁ with
  | nil => intro _ h; cases h
  | cons p t ih =>
    rcases p with ⟨k, c⟩
    exact nonzero_mergeAdd (nonzero_mulTerm k c hnz₂) ih

theorem length_mulList_le {K : Type} [OrderedAddKey K] (l₁ l₂ : List (K × Rat)) :
    (mulList l₁ l₂).length ≤ l₁.length * l₂.length := by
  induction l₁ with
  | nil => simp [mulList]
  | cons p t ih =>
    rcases p with ⟨k, c⟩
    simp only [mulList, List.length_cons, Nat.succ_mul]
    have h1 := length_mergeAdd_le (mulTerm k c l₂) (mulList t l₂)
    have h2 := length_mulTerm_le k c l₂
    omega

theorem support_mulList_subset {K : Type} [OrderedAddKey K] (l₁ l₂ : List (K × Rat)) :
    ∀ m ∈ (mulList l₁ l₂).map Prod.fst,
      ∃ a ∈ l₁.map Prod.fst, ∃ b ∈ l₂.map Prod.fst, m = OrderedAddKey.add a b := by
  induction l₁ with
  | nil => intro _ h; cases h
  | cons p t ih =>
    rcases p with ⟨k, c⟩
    intro m hm
    rcases support_mergeAdd_subset (mulTerm k c l₂) (mulList t l₂) m hm with h1 | h2
    · rcases support_mulTerm_subset k c l₂ m h1 with ⟨b, hb, rfl⟩
      exact ⟨k, by simp, b, hb, rfl⟩
    · rcases ih m h2 with ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, List.mem_cons_of_mem _ ha, b, hb, rfl⟩

theorem lookup_mulList {K : Type} [OrderedAddKey K] (l₁ : List (K × Rat))
    {l₂ : List (K × Rat)} (hs₂ : Sorted l₂) (m : K) :
    lookup (mulList l₁ l₂) m =
      (l₁.map (fun p =>
        (l₂.map (fun q => if OrderedAddKey.add p.1 q.1 = m then p.2 * q.2 else 0)).sum)).sum := by
  induction l₁ with
  | nil => simp [mulList, lookup]
  | cons p t ih =>
    rcases p with ⟨k, c⟩
    simp only [mulList, List.map_cons, List.sum_cons]
    rw [lookup_mergeAdd (sorted_mulTerm k c hs₂) (sorted_mulList t hs₂),
      lookup_mulTerm k c hs₂, ih]

theorem evalList_mulList {K : Type} [OrderedAddKey K] (ev : K → Rat)
    (hev_add : ∀ a b, ev (OrderedAddKey.add a b) = ev a * ev b)
    (l₁ l₂ : List (K × Rat)) :
    evalList ev (mulList l₁ l₂) = evalList ev l₁ * evalList ev l₂ := by
  induction l₁ with
  | nil => simp [mulList, evalList, Rat.zero_mul]
  | cons p t ih =>
    rcases p with ⟨k, c⟩
    simp only [mulList]
    rw [evalList_mergeAdd, evalList_mulTerm ev hev_add, ih]
    simp only [evalList, List.map_cons, List.sum_cons]
    grind

theorem mulList_comm {K : Type} [OrderedAddKey K] {l₁ l₂ : List (K × Rat)}
    (hs₁ : Sorted l₁) (hnz₁ : Nonzero l₁)
    (hs₂ : Sorted l₂) (hnz₂ : Nonzero l₂) :
    mulList l₁ l₂ = mulList l₂ l₁ := by
  apply ext (sorted_mulList l₁ hs₂) (nonzero_mulList l₁ hnz₂)
    (sorted_mulList l₂ hs₁) (nonzero_mulList l₂ hnz₁)
  intro m
  rw [lookup_mulList l₁ hs₂ m, lookup_mulList l₂ hs₁ m, rat_sum_map_swap]
  apply rat_sum_map_congr
  intro q _
  apply rat_sum_map_congr
  intro p _
  rw [OrderedAddKey.add_comm p.1 q.1, Rat.mul_comm p.2 q.2]

theorem mulList_mergeAdd_right {K : Type} [OrderedAddKey K] {l₁ l₂ l₃ : List (K × Rat)}
    (hs₂ : Sorted l₂) (hnz₂ : Nonzero l₂)
    (hs₃ : Sorted l₃) (hnz₃ : Nonzero l₃) :
    mulList l₁ (mergeAdd l₂ l₃) = mergeAdd (mulList l₁ l₂) (mulList l₁ l₃) := by
  apply ext (sorted_mulList l₁ (sorted_mergeAdd hs₂ hs₃))
    (nonzero_mulList l₁ (nonzero_mergeAdd hnz₂ hnz₃))
    (sorted_mergeAdd (sorted_mulList l₁ hs₂) (sorted_mulList l₁ hs₃))
    (nonzero_mergeAdd (nonzero_mulList l₁ hnz₂) (nonzero_mulList l₁ hnz₃))
  intro m
  induction l₁ with
  | nil => simp [mulList, lookup]
  | cons p t ih =>
    rcases p with ⟨k, c⟩
    simp only [mulList]
    rw [lookup_mergeAdd (sorted_mulTerm k c (sorted_mergeAdd hs₂ hs₃))
        (sorted_mulList t (sorted_mergeAdd hs₂ hs₃)),
      mulTerm_mergeAdd,
      lookup_mergeAdd (sorted_mulTerm k c hs₂) (sorted_mulTerm k c hs₃),
      ih,
      lookup_mergeAdd (sorted_mulList t hs₂) (sorted_mulList t hs₃),
      lookup_mergeAdd (sorted_mergeAdd (sorted_mulTerm k c hs₂) (sorted_mulList t hs₂))
        (sorted_mergeAdd (sorted_mulTerm k c hs₃) (sorted_mulList t hs₃)),
      lookup_mergeAdd (sorted_mulTerm k c hs₂) (sorted_mulList t hs₂),
      lookup_mergeAdd (sorted_mulTerm k c hs₃) (sorted_mulList t hs₃)]
    grind

theorem mulList_mergeAdd_left {K : Type} [OrderedAddKey K] {l₁ l₂ l₃ : List (K × Rat)}
    (hs₁ : Sorted l₁) (hnz₁ : Nonzero l₁)
    (hs₂ : Sorted l₂) (hnz₂ : Nonzero l₂)
    (hs₃ : Sorted l₃) (hnz₃ : Nonzero l₃) :
    mulList (mergeAdd l₁ l₂) l₃ = mergeAdd (mulList l₁ l₃) (mulList l₂ l₃) := by
  rw [mulList_comm (sorted_mergeAdd hs₁ hs₂) (nonzero_mergeAdd hnz₁ hnz₂) hs₃ hnz₃,
    mulList_mergeAdd_right hs₁ hnz₁ hs₂ hnz₂,
    mulList_comm hs₃ hnz₃ hs₁ hnz₁,
    mulList_comm hs₃ hnz₃ hs₂ hnz₂]

theorem mulList_mulTerm_left {K : Type} [OrderedAddKey K]
    (a : K) (ca : Rat) (l₂ l₃ : List (K × Rat)) :
    mulList (mulTerm a ca l₂) l₃ = mulTerm a ca (mulList l₂ l₃) := by
  by_cases hca : ca = 0
  · subst hca; simp [mulTerm, mulList]
  · induction l₂ with
    | nil => simp [mulTerm, mulList, hca]
    | cons p t₂ ih =>
      rcases p with ⟨b, cb⟩
      have hhead : mulTerm a ca ((b, cb) :: t₂) =
          (OrderedAddKey.add a b, ca * cb) :: mulTerm a ca t₂ := by
        simp [mulTerm, hca]
      rw [hhead]
      simp only [mulList]
      rw [← mulTerm_mulTerm a b ca cb l₃, ih, ← mulTerm_mergeAdd]

theorem mulList_assoc {K : Type} [OrderedAddKey K] {l₁ l₂ l₃ : List (K × Rat)}
    (hs₂ : Sorted l₂) (hnz₂ : Nonzero l₂)
    (hs₃ : Sorted l₃) (hnz₃ : Nonzero l₃) :
    mulList (mulList l₁ l₂) l₃ = mulList l₁ (mulList l₂ l₃) := by
  induction l₁ with
  | nil => simp [mulList]
  | cons p t₁ ih =>
    rcases p with ⟨a, ca⟩
    simp only [mulList]
    rw [mulList_mergeAdd_left (sorted_mulTerm a ca hs₂) (nonzero_mulTerm a ca hnz₂)
        (sorted_mulList t₁ hs₂) (nonzero_mulList t₁ hnz₂) hs₃ hnz₃,
      mulList_mulTerm_left, ih]

theorem mulList_nil_right {K : Type} [OrderedAddKey K] (l : List (K × Rat)) :
    mulList l [] = [] := by
  induction l with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨k, c⟩
    simp only [mulList, ih]
    have : mulTerm k c [] = [] := by unfold mulTerm; split <;> rfl
    rw [this, mergeAdd_nil_left]

theorem mulList_one_left {K : Type} [OrderedAddKey K] (l : List (K × Rat)) :
    mulList [(OrderedAddKey.zero, 1)] l = l := by
  have h1 : (1 : Rat) ≠ 0 := by decide
  simp only [mulList, mulTerm, h1, ↓reduceIte, mergeAdd_nil_right]
  induction l with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨k, c⟩
    simp [OrderedAddKey.zero_add, Rat.one_mul]

/-- Last (maximum-key) term of a nonempty list. -/
def lastPair {K : Type} : (l : List (K × Rat)) → l ≠ [] → K × Rat
  | [p], _ => p
  | _ :: b :: t, _ => lastPair (b :: t) (List.cons_ne_nil _ _)

theorem lastPair_mem {K : Type} (l : List (K × Rat)) (hl : l ≠ []) :
    lastPair l hl ∈ l := by
  match l with
  | [] => exact absurd rfl hl
  | [p] => simp [lastPair]
  | a :: b :: t =>
    exact List.mem_cons_of_mem a (lastPair_mem (b :: t) (List.cons_ne_nil _ _))

theorem lastPair_max {K : Type} [KeyOrder K] (l : List (K × Rat)) (hl : l ≠ [])
    (hs : Sorted l) :
    ∀ p ∈ l, KeyOrder.lt p.1 (lastPair l hl).1 ∨ p = lastPair l hl := by
  match l with
  | [] => exact absurd rfl hl
  | [q] =>
    intro p hp
    simp only [List.mem_singleton] at hp
    exact Or.inr hp
  | a :: b :: t =>
    rw [sorted_cons] at hs
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact Or.inl (hs.1 (lastPair (b :: t) (List.cons_ne_nil _ _))
        (lastPair_mem (b :: t) (List.cons_ne_nil _ _)))
    · exact lastPair_max (b :: t) (List.cons_ne_nil _ _) hs.2 p hp'

/-- Leading term product lemma: the coefficient of `k₁ + k₂` in `l₁ * l₂` equals `c₁ * c₂`. -/
theorem lookup_mulList_lastPair {K : Type} [OrderedAddKey K]
    {l₁ l₂ : List (K × Rat)}
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ [])
    (hs₁ : Sorted l₁) (hs₂ : Sorted l₂) :
    lookup (mulList l₁ l₂) (OrderedAddKey.add (lastPair l₁ h₁).1 (lastPair l₂ h₂).1) =
      (lastPair l₁ h₁).2 * (lastPair l₂ h₂).2 := by
  let p₁ := lastPair l₁ h₁
  let p₂ := lastPair l₂ h₂
  change lookup (mulList l₁ l₂) (OrderedAddKey.add p₁.1 p₂.1) = p₁.2 * p₂.2
  rw [lookup_mulList l₁ hs₂ (OrderedAddKey.add p₁.1 p₂.1)]
  rw [rat_sum_map_eq_single l₁ _ p₁ (nodup_of_sorted hs₁) (lastPair_mem l₁ h₁)]
  · rw [rat_sum_map_eq_single l₂ _ p₂ (nodup_of_sorted hs₂) (lastPair_mem l₂ h₂)]
    · simp
    · intro q hq hne
      have hltq : KeyOrder.lt q.1 p₂.1 := by
        rcases lastPair_max l₂ h₂ hs₂ q hq with hlt | heq
        · exact hlt
        · exact absurd heq hne
      have hltadd : KeyOrder.lt (OrderedAddKey.add p₁.1 q.1) (OrderedAddKey.add p₁.1 p₂.1) :=
        OrderedAddKey.add_lt_add_left p₁.1 hltq
      have hneadd : OrderedAddKey.add p₁.1 q.1 ≠ OrderedAddKey.add p₁.1 p₂.1 :=
        fun h => KeyOrder.lt_irrefl _ (h ▸ hltadd)
      simp [hneadd]
  · intro q₁ hq₁ hne₁
    have hlt₁ : KeyOrder.lt q₁.1 p₁.1 := by
      rcases lastPair_max l₁ h₁ hs₁ q₁ hq₁ with hlt | heq
      · exact hlt
      · exact absurd heq hne₁
    apply rat_sum_map_eq_zero
    intro q₂ hq₂
    have hltadd : KeyOrder.lt (OrderedAddKey.add q₁.1 q₂.1) (OrderedAddKey.add p₁.1 p₂.1) := by
      rcases lastPair_max l₂ h₂ hs₂ q₂ hq₂ with hlt₂ | heq₂
      · exact add_lt_add hlt₁ hlt₂
      · rw [heq₂]; exact add_lt_add_right p₂.1 hlt₁
    have hneadd : OrderedAddKey.add q₁.1 q₂.1 ≠ OrderedAddKey.add p₁.1 p₂.1 :=
      fun h => KeyOrder.lt_irrefl _ (h ▸ hltadd)
    simp [hneadd]

/-- Integral domain property for canonical sparse lists. -/
theorem mulList_eq_nil_iff {K : Type} [OrderedAddKey K]
    {l₁ l₂ : List (K × Rat)}
    (hs₁ : Sorted l₁) (hnz₁ : Nonzero l₁)
    (hs₂ : Sorted l₂) (hnz₂ : Nonzero l₂) :
    mulList l₁ l₂ = [] ↔ l₁ = [] ∨ l₂ = [] := by
  constructor
  · intro hmul
    by_cases h₁ : l₁ = []
    · exact Or.inl h₁
    · by_cases h₂ : l₂ = []
      · exact Or.inr h₂
      · exfalso
        have hlead := lookup_mulList_lastPair h₁ h₂ hs₁ hs₂
        rw [hmul, lookup_nil] at hlead
        have hc₁ : (lastPair l₁ h₁).2 ≠ 0 := hnz₁ _ (lastPair_mem l₁ h₁)
        have hc₂ : (lastPair l₂ h₂).2 ≠ 0 := hnz₂ _ (lastPair_mem l₂ h₂)
        rcases Rat.mul_eq_zero.mp hlead.symm with h0 | h0
        · exact hc₁ h0
        · exact hc₂ h0
  · rintro (rfl | rfl)
    · rfl
    · exact mulList_nil_right l₁

end SparseAssoc

/-! ### KeyOrder / OrderedAddKey instances for `Nat` and `Monomial n` -/

instance instKeyOrderNat : SparseAssoc.KeyOrder Nat where
  decEq := inferInstance
  lt := (· < ·)
  decLt := inferInstance
  lt_irrefl := Nat.lt_irrefl
  lt_trans := @Nat.lt_trans
  lt_trichotomy := Nat.lt_trichotomy

instance instOrderedAddKeyNat : SparseAssoc.OrderedAddKey Nat where
  zero := 0
  add := (· + ·)
  add_comm := Nat.add_comm
  add_assoc := Nat.add_assoc
  zero_add := Nat.zero_add
  add_zero := Nat.add_zero
  add_lt_add_left := fun c h => Nat.add_lt_add_left h c

instance instKeyOrderMonomial (n : Nat) : SparseAssoc.KeyOrder (Monomial n) where
  decEq := inferInstance
  lt := Monomial.lt
  decLt := Monomial.instDecidableRelLt
  lt_irrefl := Monomial.lt_irrefl
  lt_trans := @Monomial.lt_trans n
  lt_trichotomy := Monomial.lt_trichotomy

instance instOrderedAddKeyMonomial (n : Nat) : SparseAssoc.OrderedAddKey (Monomial n) where
  zero := Monomial.zero n
  add := Monomial.add
  add_comm := Monomial.add_comm
  add_assoc := Monomial.add_assoc
  zero_add := Monomial.zero_add
  add_zero := Monomial.add_zero
  add_lt_add_left := fun c h => Monomial.add_lt_add_left c h

/-! ## Section 2: Canonical Sparse Univariate Polynomials (`UniPoly`) -/

/-- Canonical sparse univariate polynomial over `Rat`:
`terms` is strictly sorted by ascending exponent and contains only nonzero coefficients. -/
structure UniPoly where
  terms : List (Nat × Rat)
  sorted : terms.Pairwise (fun a b => a.1 < b.1)
  nonzero : ∀ p ∈ terms, p.2 ≠ 0

namespace UniPoly

private theorem mk_eq_iff {p q : UniPoly} : p = q ↔ p.terms = q.terms := by
  cases p; cases q
  constructor
  · intro h; cases h; rfl
  · intro h; cases h; rfl

instance : DecidableEq UniPoly := fun p q =>
  if h : p.terms = q.terms then
    isTrue (mk_eq_iff.mpr h)
  else
    isFalse (fun hpq => h (mk_eq_iff.mp hpq))

/-- Coefficient of `X^e` in `p`. -/
def coeff (p : UniPoly) (e : Nat) : Rat :=
  SparseAssoc.lookup p.terms e

/-- Support (list of exponents with nonzero coefficients) of `p`. -/
def support (p : UniPoly) : List Nat :=
  p.terms.map Prod.fst

/-- Number of nonzero terms in `p`. -/
def sparsity (p : UniPoly) : Nat :=
  p.terms.length

theorem support_nodup (p : UniPoly) : p.support.Nodup :=
  SparseAssoc.support_nodup p.sorted

theorem mem_support_iff (p : UniPoly) (e : Nat) : e ∈ p.support ↔ p.coeff e ≠ 0 :=
  SparseAssoc.mem_support_iff p.sorted p.nonzero e

/-- Extensionality for `UniPoly`: equal coefficients at every exponent implies equality. -/
theorem ext {p q : UniPoly} (h : ∀ e : Nat, p.coeff e = q.coeff e) : p = q :=
  mk_eq_iff.mpr (SparseAssoc.ext p.sorted p.nonzero q.sorted q.nonzero h)

/-- The zero univariate polynomial. -/
def zero : UniPoly :=
  ⟨[], List.Pairwise.nil, fun _ h => by cases h⟩

/-- Monomial `c * X^e`. -/
def monomial (e : Nat) (c : Rat) : UniPoly :=
  ⟨SparseAssoc.singleton e c,
    SparseAssoc.sorted_singleton e c,
    SparseAssoc.nonzero_singleton e c⟩

/-- Constant polynomial `c`. -/
def const (c : Rat) : UniPoly :=
  monomial 0 c

/-- Indeterminate `X`. -/
def X : UniPoly :=
  monomial 1 1

/-- Scalar multiplication `c • p`. -/
def scale (c : Rat) (p : UniPoly) : UniPoly :=
  ⟨SparseAssoc.scaleList c p.terms,
    SparseAssoc.sorted_scaleList c p.sorted,
    SparseAssoc.nonzero_scaleList c p.nonzero⟩

/-- Addition of univariate polynomials. -/
def add (p q : UniPoly) : UniPoly :=
  ⟨SparseAssoc.mergeAdd p.terms q.terms,
    SparseAssoc.sorted_mergeAdd p.sorted q.sorted,
    SparseAssoc.nonzero_mergeAdd p.nonzero q.nonzero⟩

/-- Negation of a univariate polynomial. -/
def neg (p : UniPoly) : UniPoly :=
  ⟨SparseAssoc.negList p.terms,
    SparseAssoc.sorted_negList p.sorted,
    SparseAssoc.nonzero_negList p.nonzero⟩

/-- Subtraction of univariate polynomials. -/
def sub (p q : UniPoly) : UniPoly :=
  add p (neg q)

/-- Multiplication of univariate polynomials. -/
def mul (p q : UniPoly) : UniPoly :=
  ⟨SparseAssoc.mulList p.terms q.terms,
    SparseAssoc.sorted_mulList p.terms q.sorted,
    SparseAssoc.nonzero_mulList p.terms q.nonzero⟩

/-- Natural-number power `p ^ k`. -/
def pow (p : UniPoly) : Nat → UniPoly
  | 0 => const 1
  | k + 1 => mul (pow p k) p

/-- Normalize an arbitrary list of `(exponent, coeff)` terms into a canonical `UniPoly`. -/
def ofTerms (ts : List (Nat × Rat)) : UniPoly :=
  ⟨SparseAssoc.ofTermsList ts,
    SparseAssoc.sorted_ofTermsList ts,
    SparseAssoc.nonzero_ofTermsList ts⟩

/-- Natural-number degree (`0` for the zero polynomial, otherwise the largest exponent). -/
def natDegree (p : UniPoly) : Nat :=
  if h : p.terms = [] then 0 else (SparseAssoc.lastPair p.terms h).1

instance : Zero UniPoly := ⟨UniPoly.zero⟩
instance : One UniPoly := ⟨UniPoly.const 1⟩
instance : Add UniPoly := ⟨UniPoly.add⟩
instance : Neg UniPoly := ⟨UniPoly.neg⟩
instance : Sub UniPoly := ⟨UniPoly.sub⟩
instance : Mul UniPoly := ⟨UniPoly.mul⟩
instance : HPow UniPoly Nat UniPoly := ⟨UniPoly.pow⟩

/-! ### Coefficient lemmas for `UniPoly` -/

@[simp]
theorem coeff_zero (e : Nat) : (0 : UniPoly).coeff e = 0 := rfl

@[simp]
theorem coeff_monomial (e e' : Nat) (c : Rat) :
    (monomial e c).coeff e' = if e = e' then c else 0 :=
  SparseAssoc.lookup_singleton e e' c

@[simp]
theorem coeff_const (c : Rat) (e : Nat) :
    (const c).coeff e = if 0 = e then c else 0 :=
  coeff_monomial 0 e c

@[simp]
theorem coeff_one (e : Nat) :
    (1 : UniPoly).coeff e = if 0 = e then 1 else 0 :=
  coeff_const 1 e

@[simp]
theorem coeff_X (e : Nat) :
    X.coeff e = if 1 = e then 1 else 0 :=
  coeff_monomial 1 e 1

@[simp]
theorem coeff_scale (c : Rat) (p : UniPoly) (e : Nat) :
    (scale c p).coeff e = c * p.coeff e :=
  SparseAssoc.lookup_scaleList c p.terms e

@[simp]
theorem coeff_add (p q : UniPoly) (e : Nat) :
    (p + q).coeff e = p.coeff e + q.coeff e :=
  SparseAssoc.lookup_mergeAdd p.sorted q.sorted e

@[simp]
theorem coeff_neg (p : UniPoly) (e : Nat) :
    (-p).coeff e = -(p.coeff e) :=
  SparseAssoc.lookup_negList p.terms e

@[simp]
theorem coeff_sub (p q : UniPoly) (e : Nat) :
    (p - q).coeff e = p.coeff e - q.coeff e := by
  change (p + (-q)).coeff e = p.coeff e - q.coeff e
  rw [coeff_add, coeff_neg, Rat.sub_eq_add_neg]

theorem coeff_ofTerms (ts : List (Nat × Rat)) (e : Nat) :
    (ofTerms ts).coeff e = (ts.map (fun p => if p.1 = e then p.2 else 0)).sum :=
  SparseAssoc.lookup_ofTermsList ts e

theorem const_zero : const 0 = (0 : UniPoly) := by
  apply ext; intro e; simp

theorem monomial_zero_coeff (e : Nat) : monomial e 0 = (0 : UniPoly) := by
  apply ext; intro e'; simp

/-! ### Ring laws for `UniPoly` -/

theorem add_comm (p q : UniPoly) : p + q = q + p := by
  apply ext; intro e; rw [coeff_add, coeff_add, Rat.add_comm]

theorem add_assoc (p q r : UniPoly) : (p + q) + r = p + (q + r) := by
  apply ext; intro e; rw [coeff_add, coeff_add, coeff_add, coeff_add, Rat.add_assoc]

theorem zero_add (p : UniPoly) : (0 : UniPoly) + p = p := by
  apply ext; intro e; rw [coeff_add, coeff_zero, Rat.zero_add]

theorem add_zero (p : UniPoly) : p + (0 : UniPoly) = p := by
  apply ext; intro e; rw [coeff_add, coeff_zero, Rat.add_zero]

theorem sub_eq_add_neg (p q : UniPoly) : p - q = p + (-q) := rfl

theorem add_neg_cancel (p : UniPoly) : p + (-p) = 0 := by
  apply ext; intro e; rw [coeff_add, coeff_neg, coeff_zero, Rat.add_neg_cancel]

theorem sub_self (p : UniPoly) : p - p = 0 :=
  add_neg_cancel p

theorem sub_zero (p : UniPoly) : p - 0 = p := by
  apply ext; intro e; rw [coeff_sub, coeff_zero]; grind

theorem mul_comm (p q : UniPoly) : p * q = q * p :=
  mk_eq_iff.mpr (SparseAssoc.mulList_comm p.sorted p.nonzero q.sorted q.nonzero)

theorem mul_assoc (p q r : UniPoly) : (p * q) * r = p * (q * r) :=
  mk_eq_iff.mpr (SparseAssoc.mulList_assoc q.sorted q.nonzero r.sorted r.nonzero)

theorem zero_mul (p : UniPoly) : (0 : UniPoly) * p = 0 := rfl

theorem mul_zero (p : UniPoly) : p * (0 : UniPoly) = 0 :=
  mk_eq_iff.mpr (SparseAssoc.mulList_nil_right p.terms)

theorem one_mul (p : UniPoly) : (1 : UniPoly) * p = p := by
  apply mk_eq_iff.mpr
  have h1 : (1 : Rat) ≠ 0 := by decide
  change SparseAssoc.mulList (if (1 : Rat) = 0 then [] else [(0, 1)]) p.terms = p.terms
  simp only [h1, ↓reduceIte]
  exact SparseAssoc.mulList_one_left p.terms

theorem mul_one (p : UniPoly) : p * (1 : UniPoly) = p := by
  rw [mul_comm, one_mul]

theorem mul_add (p q r : UniPoly) : p * (q + r) = p * q + p * r :=
  mk_eq_iff.mpr (SparseAssoc.mulList_mergeAdd_right q.sorted q.nonzero r.sorted r.nonzero)

theorem add_mul (p q r : UniPoly) : (p + q) * r = p * r + q * r :=
  mk_eq_iff.mpr (SparseAssoc.mulList_mergeAdd_left p.sorted p.nonzero q.sorted q.nonzero r.sorted r.nonzero)

theorem neg_mul (p q : UniPoly) : (-p) * q = -(p * q) := by
  have h : (-p) * q + p * q = 0 := by
    rw [← add_mul, add_comm (-p) p, add_neg_cancel, zero_mul]
  calc (-p) * q = (-p) * q + 0 := (add_zero _).symm
    _ = (-p) * q + (p * q + -(p * q)) := by rw [add_neg_cancel]
    _ = ((-p) * q + p * q) + -(p * q) := (add_assoc _ _ _).symm
    _ = 0 + -(p * q) := by rw [h]
    _ = -(p * q) := zero_add _

theorem mul_neg (p q : UniPoly) : p * (-q) = -(p * q) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem mul_sub (p q r : UniPoly) : p * (q - r) = p * q - p * r := by
  rw [sub_eq_add_neg, mul_add, mul_neg, sub_eq_add_neg]

theorem sub_mul (p q r : UniPoly) : (p - q) * r = p * r - q * r := by
  rw [sub_eq_add_neg, add_mul, neg_mul, sub_eq_add_neg]

theorem scale_eq_const_mul (c : Rat) (p : UniPoly) : scale c p = const c * p := by
  apply ext; intro e
  rw [coeff_scale]
  change c * p.coeff e = SparseAssoc.lookup (SparseAssoc.mulList (SparseAssoc.singleton 0 c) p.terms) e
  unfold SparseAssoc.singleton
  split
  · rename_i hc
    subst hc
    simp [SparseAssoc.mulList, SparseAssoc.lookup, Rat.zero_mul]
  · rename_i hc
    simp only [SparseAssoc.mulList, SparseAssoc.mergeAdd_nil_right]
    have hmt : SparseAssoc.mulTerm 0 c p.terms = SparseAssoc.scaleList c p.terms := by
      simp only [SparseAssoc.mulTerm, SparseAssoc.scaleList, hc, ↓reduceIte]
      apply List.map_congr_left
      intro q _
      change (0 + q.1, c * q.2) = (q.1, c * q.2)
      simp
    rw [hmt, SparseAssoc.lookup_scaleList]
    rfl

theorem mul_monomial (e₁ e₂ : Nat) (c₁ c₂ : Rat) :
    monomial e₁ c₁ * monomial e₂ c₂ = monomial (e₁ + e₂) (c₁ * c₂) := by
  apply ext; intro e
  rw [coeff_monomial]
  change SparseAssoc.lookup (SparseAssoc.mulList (SparseAssoc.singleton e₁ c₁) (SparseAssoc.singleton e₂ c₂)) e =
    if e₁ + e₂ = e then c₁ * c₂ else 0
  rw [SparseAssoc.lookup_mulList _ (SparseAssoc.sorted_singleton e₂ c₂)]
  unfold SparseAssoc.singleton
  by_cases hc₁ : c₁ = 0
  · subst hc₁; simp [Rat.zero_mul]
  · by_cases hc₂ : c₂ = 0
    · subst hc₂
      simp [hc₁, Rat.mul_zero, Rat.add_zero]
    · simp only [hc₁, hc₂, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Rat.add_zero]
      rfl

/-! ### Evaluation of `UniPoly` -/

/-- Evaluate univariate polynomial `p` at `t : Rat`. -/
def eval (p : UniPoly) (t : Rat) : Rat :=
  SparseAssoc.evalList (fun e => t ^ e) p.terms

theorem eval_eq_sum (p : UniPoly) (t : Rat) :
    p.eval t = (p.terms.map (fun (e, c) => c * t ^ e)).sum := rfl

@[simp]
theorem eval_zero (t : Rat) : (0 : UniPoly).eval t = 0 := rfl

@[simp]
theorem eval_monomial (e : Nat) (c t : Rat) :
    (monomial e c).eval t = c * t ^ e :=
  SparseAssoc.evalList_singleton (fun k => t ^ k) e c

@[simp]
theorem eval_const (c t : Rat) : (const c).eval t = c := by
  rw [const, eval_monomial, Rat.pow_zero, Rat.mul_one]

@[simp]
theorem eval_one (t : Rat) : (1 : UniPoly).eval t = 1 :=
  eval_const 1 t

@[simp]
theorem eval_X (t : Rat) : X.eval t = t := by
  rw [X, eval_monomial, rat_pow_one, Rat.one_mul]

@[simp]
theorem eval_scale (c : Rat) (p : UniPoly) (t : Rat) :
    (scale c p).eval t = c * p.eval t :=
  SparseAssoc.evalList_scaleList (fun k => t ^ k) c p.terms

@[simp]
theorem eval_add (p q : UniPoly) (t : Rat) :
    (p + q).eval t = p.eval t + q.eval t :=
  SparseAssoc.evalList_mergeAdd (fun k => t ^ k) p.terms q.terms

@[simp]
theorem eval_neg (p : UniPoly) (t : Rat) :
    (-p).eval t = -(p.eval t) :=
  SparseAssoc.evalList_negList (fun k => t ^ k) p.terms

@[simp]
theorem eval_sub (p q : UniPoly) (t : Rat) :
    (p - q).eval t = p.eval t - q.eval t := by
  rw [sub_eq_add_neg, eval_add, eval_neg, Rat.sub_eq_add_neg]

@[simp]
theorem eval_mul (p q : UniPoly) (t : Rat) :
    (p * q).eval t = p.eval t * q.eval t :=
  SparseAssoc.evalList_mulList (fun k => t ^ k) (fun a b => rat_pow_add t a b) p.terms q.terms

@[simp]
theorem pow_zero (p : UniPoly) : p ^ (0 : Nat) = 1 := rfl

@[simp]
theorem pow_succ (p : UniPoly) (k : Nat) : p ^ (k + 1) = (p ^ k) * p := rfl

@[simp]
theorem eval_pow (p : UniPoly) (k : Nat) (t : Rat) :
    (p ^ k).eval t = (p.eval t) ^ k := by
  induction k with
  | zero => simp [Rat.pow_zero]
  | succ k ih =>
    rw [pow_succ, eval_mul, ih, Rat.pow_succ]

theorem eval_ofTerms (ts : List (Nat × Rat)) (t : Rat) :
    (ofTerms ts).eval t = (ts.map (fun (e, c) => c * t ^ e)).sum :=
  SparseAssoc.evalList_ofTermsList (fun k => t ^ k) ts

/-! ### Support and sparsity bounds for `UniPoly` -/

theorem sparsity_zero : (0 : UniPoly).sparsity = 0 := rfl

theorem sparsity_eq_zero_iff (p : UniPoly) : p.sparsity = 0 ↔ p = 0 := by
  rw [sparsity, List.length_eq_zero_iff, mk_eq_iff]
  rfl

theorem sparsity_add_le (p q : UniPoly) :
    (p + q).sparsity ≤ p.sparsity + q.sparsity :=
  SparseAssoc.length_mergeAdd_le p.terms q.terms

theorem sparsity_neg (p : UniPoly) : (-p).sparsity = p.sparsity :=
  SparseAssoc.length_negList p.terms

theorem sparsity_sub_le (p q : UniPoly) :
    (p - q).sparsity ≤ p.sparsity + q.sparsity := by
  simpa [sub_eq_add_neg, sparsity_neg] using sparsity_add_le p (-q)

theorem sparsity_scale_le (c : Rat) (p : UniPoly) :
    (scale c p).sparsity ≤ p.sparsity :=
  SparseAssoc.length_scaleList_le c p.terms

theorem sparsity_mul_le (p q : UniPoly) :
    (p * q).sparsity ≤ p.sparsity * q.sparsity :=
  SparseAssoc.length_mulList_le p.terms q.terms

theorem support_add_subset (p q : UniPoly) :
    ∀ e ∈ (p + q).support, e ∈ p.support ∨ e ∈ q.support :=
  SparseAssoc.support_mergeAdd_subset p.terms q.terms

theorem support_neg (p : UniPoly) : (-p).support = p.support :=
  SparseAssoc.support_negList p.terms

theorem support_sub_subset (p q : UniPoly) :
    ∀ e ∈ (p - q).support, e ∈ p.support ∨ e ∈ q.support := by
  intro e he
  simpa [sub_eq_add_neg, support_neg] using support_add_subset p (-q) e he

theorem support_scale_subset (c : Rat) (p : UniPoly) :
    ∀ e ∈ (scale c p).support, e ∈ p.support :=
  SparseAssoc.support_scaleList_subset c p.terms

theorem support_mul_subset (p q : UniPoly) :
    ∀ e ∈ (p * q).support, ∃ a ∈ p.support, ∃ b ∈ q.support, e = a + b :=
  SparseAssoc.support_mulList_subset p.terms q.terms

/-! ### Degree, integral domain, linear division, and root bound for `UniPoly` -/

theorem mul_eq_zero (p q : UniPoly) : p * q = 0 ↔ p = 0 ∨ q = 0 := by
  rw [mk_eq_iff, mk_eq_iff, mk_eq_iff]
  exact SparseAssoc.mulList_eq_nil_iff p.sorted p.nonzero q.sorted q.nonzero

theorem le_natDegree_of_mem_support {p : UniPoly} {e : Nat} (he : e ∈ p.support) :
    e ≤ p.natDegree := by
  unfold natDegree
  split
  · rename_i hnil
    simp [support, hnil] at he
  · rename_i hne
    rcases List.mem_map.mp he with ⟨q, hq, rfl⟩
    rcases SparseAssoc.lastPair_max p.terms hne p.sorted q hq with hlt | heq
    · exact Nat.le_of_lt hlt
    · rw [heq]; exact Nat.le_refl _

theorem natDegree_mem_support {p : UniPoly} (hp : p ≠ 0) :
    p.natDegree ∈ p.support := by
  have hne : p.terms ≠ [] := fun h => hp (mk_eq_iff.mpr h)
  unfold natDegree
  simp only [hne, ↓reduceDIte]
  exact List.mem_map.mpr ⟨_, SparseAssoc.lastPair_mem p.terms hne, rfl⟩

theorem natDegree_zero : (0 : UniPoly).natDegree = 0 := rfl

theorem natDegree_le_of_forall_mem_support {p : UniPoly} {d : Nat}
    (h : ∀ e ∈ p.support, e ≤ d) : p.natDegree ≤ d := by
  by_cases hp : p = 0
  · subst hp; rw [natDegree_zero]; exact Nat.zero_le d
  · exact h p.natDegree (natDegree_mem_support hp)

theorem coeff_eq_zero_of_gt_natDegree {p : UniPoly} {e : Nat} (h : p.natDegree < e) :
    p.coeff e = 0 := by
  exact Decidable.byContradiction fun hne => by
    have hmem : e ∈ p.support := (mem_support_iff p e).mpr hne
    have hle := le_natDegree_of_mem_support hmem
    omega

theorem natDegree_mul {p q : UniPoly} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).natDegree = p.natDegree + q.natDegree := by
  have hp' : p.terms ≠ [] := fun h => hp (mk_eq_iff.mpr h)
  have hq' : q.terms ≠ [] := fun h => hq (mk_eq_iff.mpr h)
  have hle : (p * q).natDegree ≤ p.natDegree + q.natDegree := by
    apply natDegree_le_of_forall_mem_support
    intro e he
    rcases support_mul_subset p q e he with ⟨a, ha, b, hb, rfl⟩
    exact Nat.add_le_add (le_natDegree_of_mem_support ha) (le_natDegree_of_mem_support hb)
  have hge : p.natDegree + q.natDegree ≤ (p * q).natDegree := by
    apply le_natDegree_of_mem_support
    rw [mem_support_iff]
    have hlead : SparseAssoc.lookup (SparseAssoc.mulList p.terms q.terms)
        ((SparseAssoc.lastPair p.terms hp').1 + (SparseAssoc.lastPair q.terms hq').1) =
        (SparseAssoc.lastPair p.terms hp').2 * (SparseAssoc.lastPair q.terms hq').2 :=
      SparseAssoc.lookup_mulList_lastPair hp' hq' p.sorted q.sorted
    have hpdeg : p.natDegree = (SparseAssoc.lastPair p.terms hp').1 := by
      simp [natDegree, hp']
    have hqdeg : q.natDegree = (SparseAssoc.lastPair q.terms hq').1 := by
      simp [natDegree, hq']
    rw [hpdeg, hqdeg]
    change SparseAssoc.lookup (SparseAssoc.mulList p.terms q.terms)
      ((SparseAssoc.lastPair p.terms hp').1 + (SparseAssoc.lastPair q.terms hq').1) ≠ 0
    rw [hlead]
    intro h0
    rcases Rat.mul_eq_zero.mp h0 with h1 | h2
    · exact p.nonzero _ (SparseAssoc.lastPair_mem p.terms hp') h1
    · exact q.nonzero _ (SparseAssoc.lastPair_mem q.terms hq') h2
  omega

theorem natDegree_X_sub_const (r : Rat) : (X - const r).natDegree = 1 := by
  have hle : (X - const r).natDegree ≤ 1 := by
    apply natDegree_le_of_forall_mem_support
    intro e he
    rcases support_sub_subset X (const r) e he with hx | hr
    · rw [mem_support_iff, coeff_X] at hx
      by_cases h1 : 1 = e
      · omega
      · simp [h1] at hx
    · rw [mem_support_iff, coeff_const] at hr
      by_cases h0 : 0 = e
      · omega
      · simp [h0] at hr
  have hge : 1 ≤ (X - const r).natDegree := by
    apply le_natDegree_of_mem_support
    rw [mem_support_iff, coeff_sub, coeff_X, coeff_const]
    simp only [↓reduceIte, Nat.zero_ne_one]
    grind
  omega

/-- Auxiliary geometric-series polynomial `∑_{k=0}^{e-1} r^{e-1-k} X^k`
satisfying `(X - const r) * geomPoly e r = monomial e 1 - const (r ^ e)`. -/
private def geomPoly : Nat → Rat → UniPoly
  | 0, _ => 0
  | e + 1, r => monomial e 1 + scale r (geomPoly e r)

private theorem X_sub_const_mul_geomPoly (e : Nat) (r : Rat) :
    (X - const r) * geomPoly e r = monomial e 1 - const (r ^ e) := by
  induction e with
  | zero =>
    simp [geomPoly, mul_zero, Rat.pow_zero, const, sub_self]
  | succ e ih =>
    simp only [geomPoly]
    rw [mul_add, scale_eq_const_mul, ← mul_assoc, mul_comm (X - const r) (const r),
      mul_assoc, ih]
    have h1 : (X - const r) * monomial e 1 = monomial (e + 1) 1 - monomial e r := by
      rw [sub_mul, X, const, mul_monomial, mul_monomial]
      simp [Nat.add_comm, Rat.mul_one]
    have h2 : const r * (monomial e 1 - const (r ^ e)) =
        monomial e r - const (r ^ (e + 1)) := by
      rw [mul_sub, const, const, mul_monomial, mul_monomial]
      simp only [Nat.zero_add, Rat.mul_one, Rat.pow_succ, Rat.mul_comm r (r ^ e)]
      rfl
    rw [h1, h2]
    apply ext; intro k
    simp only [coeff_add, coeff_sub]
    grind

private def divByLinearAux (r : Rat) : List (Nat × Rat) → UniPoly
  | [] => 0
  | (e, c) :: rest => scale c (geomPoly e r) + divByLinearAux r rest

/-- Quotient of `p` upon Euclidean division by the linear factor `(X - const r)`.
Always satisfies `(X - const r) * p.divByLinear r = p - const (p.eval r)`. -/
def divByLinear (p : UniPoly) (r : Rat) : UniPoly :=
  divByLinearAux r p.terms

private theorem mul_divByLinearAux (ts : List (Nat × Rat)) (r : Rat) :
    (X - const r) * divByLinearAux r ts =
      ofTerms ts - const ((ts.map (fun p => p.2 * r ^ p.1)).sum) := by
  induction ts with
  | nil =>
    have h0 : ofTerms [] = (0 : UniPoly) := rfl
    simp only [divByLinearAux, mul_zero, h0, List.map_nil, List.sum_nil, const_zero, sub_self]
  | cons p rest ih =>
    rcases p with ⟨e, c⟩
    simp only [divByLinearAux, List.map_cons, List.sum_cons]
    rw [mul_add, scale_eq_const_mul, ← mul_assoc, mul_comm (X - const r) (const c),
      mul_assoc, X_sub_const_mul_geomPoly, ih]
    have hcm : const c * (monomial e 1 - const (r ^ e)) =
        monomial e c - const (c * r ^ e) := by
      rw [mul_sub, const, const, mul_monomial, mul_monomial]
      simp only [Nat.zero_add, Rat.mul_one]
      rfl
    rw [hcm]
    have hof : ofTerms ((e, c) :: rest) = monomial e c + ofTerms rest := rfl
    rw [hof]
    apply ext; intro k
    simp only [coeff_add, coeff_sub, coeff_const]
    split <;> grind

/-- Polynomial remainder theorem: `(X - const r) * p.divByLinear r = p - const (p.eval r)`. -/
theorem mul_divByLinear (p : UniPoly) (r : Rat) :
    (X - const r) * p.divByLinear r = p - const (p.eval r) := by
  unfold divByLinear
  rw [mul_divByLinearAux]
  have hof : ofTerms p.terms = p := by
    apply ext; intro e
    rw [coeff_ofTerms]
    by_cases hmem : e ∈ p.support
    · rcases List.mem_map.mp hmem with ⟨⟨e', c⟩, hmem', rfl⟩
      have hlookup : p.coeff e' = c := SparseAssoc.lookup_mem_of_sorted p.sorted hmem'
      rw [hlookup]
      rw [rat_sum_map_eq_single p.terms _ (e', c) (SparseAssoc.nodup_of_sorted p.sorted) hmem']
      · simp
      · intro q hq hne
        have hqne : q.1 ≠ e' := by
          intro h1
          rcases q with ⟨qk, qc⟩
          simp only at h1
          subst h1
          have hql := SparseAssoc.lookup_mem_of_sorted p.sorted hq
          have hceq : qc = c := hql.symm.trans hlookup
          subst hceq
          exact hne rfl
        simp [hqne]
    · have h0 : p.coeff e = 0 :=
        Decidable.byContradiction fun hne => hmem ((mem_support_iff p e).mpr hne)
      rw [h0]
      apply rat_sum_map_eq_zero
      intro q hq
      have hqne : q.1 ≠ e := fun h1 => hmem (List.mem_map.mpr ⟨q, hq, h1⟩)
      simp [hqne]
  rw [hof]
  rfl

/-- Exact linear factorization when `r` is a root of `p`. -/
theorem eq_mul_divByLinear_of_eval_eq_zero {p : UniPoly} {r : Rat} (h : p.eval r = 0) :
    p = (X - const r) * p.divByLinear r := by
  rw [mul_divByLinear, h, const_zero, sub_zero]

/-- Finite root bound: a nonzero univariate polynomial has at most `p.natDegree` distinct roots. -/
theorem card_roots_le_natDegree (p : UniPoly) (hp : p ≠ 0) (rs : List Rat)
    (hnodup : rs.Nodup) (hroots : ∀ r ∈ rs, p.eval r = 0) :
    rs.length ≤ p.natDegree := by
  induction rs generalizing p with
  | nil => exact Nat.zero_le _
  | cons r rs' ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hrnot, hrs'⟩
    have hr0 : p.eval r = 0 := hroots r (List.mem_cons_self ..)
    have hfac : p = (X - const r) * p.divByLinear r := eq_mul_divByLinear_of_eval_eq_zero hr0
    let q := p.divByLinear r
    have hfac' : p = (X - const r) * q := hfac
    have hqne : q ≠ 0 := by
      intro hq0
      rw [hq0, mul_zero] at hfac'
      exact hp hfac'
    have hlinne : X - const r ≠ 0 := by
      intro h0
      have hdeg := natDegree_X_sub_const r
      rw [h0, natDegree_zero] at hdeg
      omega
    have hdeg : p.natDegree = 1 + q.natDegree := by
      rw [hfac', natDegree_mul hlinne hqne, natDegree_X_sub_const]
    have hqroots : ∀ r' ∈ rs', q.eval r' = 0 := by
      intro r' hr'
      have hpr' : p.eval r' = 0 := hroots r' (List.mem_cons_of_mem r hr')
      rw [hfac', eval_mul, eval_sub, eval_X, eval_const] at hpr'
      rcases Rat.mul_eq_zero.mp hpr' with hdiff | hqr'
      · exfalso
        have heq : r' = r := by grind
        exact hrnot (heq ▸ hr')
      · exact hqr'
    have hih := ih q hqne hrs' hqroots
    simp only [List.length_cons]
    omega

/-- Over the infinite field `Rat`, a univariate polynomial vanishing everywhere is zero. -/
theorem eq_zero_of_eval_eq_zero_all {p : UniPoly} (h : ∀ t : Rat, p.eval t = 0) : p = 0 := by
  exact Decidable.byContradiction fun hp => by
    let rs : List Rat := (List.range (p.natDegree + 1)).map (fun k : Nat => (k : Rat))
    have hnodup : rs.Nodup :=
      pairwise_map_nodup List.nodup_range (fun k : Nat => (k : Rat))
        (fun hne heq => hne (Rat.natCast_inj.mp heq))
    have hle := card_roots_le_natDegree p hp rs hnodup (fun r _ => h r)
    have hlen : rs.length = p.natDegree + 1 := by simp [rs]
    omega

end UniPoly

/-! ## Section 3: Canonical Sparse Multivariate Polynomials (`MvPoly n`) -/

/-- Canonical sparse `n`-variate polynomial over `Rat`:
`terms` is strictly sorted by `Monomial.lt` and contains only nonzero coefficients. -/
structure MvPoly (n : Nat) where
  terms : List (Monomial n × Rat)
  sorted : terms.Pairwise (fun a b => a.1.lt b.1)
  nonzero : ∀ p ∈ terms, p.2 ≠ 0

namespace MvPoly

private theorem mk_eq_iff {n : Nat} {f g : MvPoly n} : f = g ↔ f.terms = g.terms := by
  cases f; cases g
  constructor
  · intro h; cases h; rfl
  · intro h; cases h; rfl

instance instDecidableEq (n : Nat) : DecidableEq (MvPoly n) := fun f g =>
  if h : f.terms = g.terms then
    isTrue (mk_eq_iff.mpr h)
  else
    isFalse (fun hfg => h (mk_eq_iff.mp hfg))

/-- Coefficient of monomial `m` in `f`. -/
def coeff {n : Nat} (f : MvPoly n) (m : Monomial n) : Rat :=
  SparseAssoc.lookup f.terms m

/-- Support (list of monomials with nonzero coefficients) of `f`. -/
def support {n : Nat} (f : MvPoly n) : List (Monomial n) :=
  f.terms.map Prod.fst

/-- Number of nonzero monomials in `f`. -/
def sparsity {n : Nat} (f : MvPoly n) : Nat :=
  f.terms.length

/-- Individual-variable degree bound: every monomial in `f.support` has exponent `≤ d`
in every variable `i : Fin n`. Correctly handles the zero polynomial for all `d ≥ 0`. -/
def degBounded {n : Nat} (f : MvPoly n) (d : Nat) : Prop :=
  ∀ m ∈ f.support, ∀ i : Fin n, m.get i ≤ d

theorem support_nodup {n : Nat} (f : MvPoly n) : f.support.Nodup :=
  SparseAssoc.support_nodup f.sorted

theorem mem_support_iff {n : Nat} (f : MvPoly n) (m : Monomial n) :
    m ∈ f.support ↔ f.coeff m ≠ 0 :=
  SparseAssoc.mem_support_iff f.sorted f.nonzero m

/-- Extensionality for `MvPoly n`: equal coefficients at every monomial implies equality. -/
theorem ext {n : Nat} {f g : MvPoly n} (h : ∀ m : Monomial n, f.coeff m = g.coeff m) : f = g :=
  mk_eq_iff.mpr (SparseAssoc.ext f.sorted f.nonzero g.sorted g.nonzero h)

/-- The zero multivariate polynomial. -/
def zero (n : Nat) : MvPoly n :=
  ⟨[], List.Pairwise.nil, fun _ h => by cases h⟩

/-- Monomial `c * x^m`. -/
def monomial {n : Nat} (m : Monomial n) (c : Rat) : MvPoly n :=
  ⟨SparseAssoc.singleton m c,
    SparseAssoc.sorted_singleton m c,
    SparseAssoc.nonzero_singleton m c⟩

/-- Constant multivariate polynomial `c`. -/
def const {n : Nat} (c : Rat) : MvPoly n :=
  monomial (Monomial.zero n) c

/-- Coordinate variable polynomial `x_i`. -/
def var {n : Nat} (i : Fin n) : MvPoly n :=
  monomial (Monomial.single n i) 1

/-- Scalar multiplication `c • f`. -/
def scale {n : Nat} (c : Rat) (f : MvPoly n) : MvPoly n :=
  ⟨SparseAssoc.scaleList c f.terms,
    SparseAssoc.sorted_scaleList c f.sorted,
    SparseAssoc.nonzero_scaleList c f.nonzero⟩

/-- Addition of multivariate polynomials. -/
def add {n : Nat} (f g : MvPoly n) : MvPoly n :=
  ⟨SparseAssoc.mergeAdd f.terms g.terms,
    SparseAssoc.sorted_mergeAdd f.sorted g.sorted,
    SparseAssoc.nonzero_mergeAdd f.nonzero g.nonzero⟩

/-- Negation of a multivariate polynomial. -/
def neg {n : Nat} (f : MvPoly n) : MvPoly n :=
  ⟨SparseAssoc.negList f.terms,
    SparseAssoc.sorted_negList f.sorted,
    SparseAssoc.nonzero_negList f.nonzero⟩

/-- Subtraction of multivariate polynomials. -/
def sub {n : Nat} (f g : MvPoly n) : MvPoly n :=
  add f (neg g)

/-- Multiplication of multivariate polynomials. -/
def mul {n : Nat} (f g : MvPoly n) : MvPoly n :=
  ⟨SparseAssoc.mulList f.terms g.terms,
    SparseAssoc.sorted_mulList f.terms g.sorted,
    SparseAssoc.nonzero_mulList f.terms g.nonzero⟩

/-- Normalize an arbitrary list of `(monomial, coeff)` terms into a canonical `MvPoly n`. -/
def ofTerms {n : Nat} (ts : List (Monomial n × Rat)) : MvPoly n :=
  ⟨SparseAssoc.ofTermsList ts,
    SparseAssoc.sorted_ofTermsList ts,
    SparseAssoc.nonzero_ofTermsList ts⟩

instance {n : Nat} : Zero (MvPoly n) := ⟨MvPoly.zero n⟩
instance {n : Nat} : One (MvPoly n) := ⟨MvPoly.const 1⟩
instance {n : Nat} : Add (MvPoly n) := ⟨MvPoly.add⟩
instance {n : Nat} : Neg (MvPoly n) := ⟨MvPoly.neg⟩
instance {n : Nat} : Sub (MvPoly n) := ⟨MvPoly.sub⟩
instance {n : Nat} : Mul (MvPoly n) := ⟨MvPoly.mul⟩

/-! ### Coefficient lemmas for `MvPoly n` -/

@[simp]
theorem coeff_zero {n : Nat} (m : Monomial n) : (0 : MvPoly n).coeff m = 0 := rfl

@[simp]
theorem coeff_monomial {n : Nat} (m m' : Monomial n) (c : Rat) :
    (monomial m c).coeff m' = if m = m' then c else 0 :=
  SparseAssoc.lookup_singleton m m' c

@[simp]
theorem coeff_const {n : Nat} (c : Rat) (m : Monomial n) :
    (const (n := n) c).coeff m = if Monomial.zero n = m then c else 0 :=
  coeff_monomial (Monomial.zero n) m c

@[simp]
theorem coeff_one {n : Nat} (m : Monomial n) :
    (1 : MvPoly n).coeff m = if Monomial.zero n = m then 1 else 0 :=
  coeff_const 1 m

@[simp]
theorem coeff_var {n : Nat} (i : Fin n) (m : Monomial n) :
    (var i).coeff m = if Monomial.single n i = m then 1 else 0 :=
  coeff_monomial (Monomial.single n i) m 1

@[simp]
theorem coeff_scale {n : Nat} (c : Rat) (f : MvPoly n) (m : Monomial n) :
    (scale c f).coeff m = c * f.coeff m :=
  SparseAssoc.lookup_scaleList c f.terms m

@[simp]
theorem coeff_add {n : Nat} (f g : MvPoly n) (m : Monomial n) :
    (f + g).coeff m = f.coeff m + g.coeff m :=
  SparseAssoc.lookup_mergeAdd f.sorted g.sorted m

@[simp]
theorem coeff_neg {n : Nat} (f : MvPoly n) (m : Monomial n) :
    (-f).coeff m = -(f.coeff m) :=
  SparseAssoc.lookup_negList f.terms m

@[simp]
theorem coeff_sub {n : Nat} (f g : MvPoly n) (m : Monomial n) :
    (f - g).coeff m = f.coeff m - g.coeff m := by
  change (f + (-g)).coeff m = f.coeff m - g.coeff m
  rw [coeff_add, coeff_neg, Rat.sub_eq_add_neg]

theorem coeff_ofTerms {n : Nat} (ts : List (Monomial n × Rat)) (m : Monomial n) :
    (ofTerms ts).coeff m = (ts.map (fun p => if p.1 = m then p.2 else 0)).sum :=
  SparseAssoc.lookup_ofTermsList ts m

/-! ### Ring laws for `MvPoly n` -/

theorem add_comm {n : Nat} (f g : MvPoly n) : f + g = g + f := by
  apply ext; intro m; rw [coeff_add, coeff_add, Rat.add_comm]

theorem add_assoc {n : Nat} (f g h : MvPoly n) : (f + g) + h = f + (g + h) := by
  apply ext; intro m; rw [coeff_add, coeff_add, coeff_add, coeff_add, Rat.add_assoc]

theorem zero_add {n : Nat} (f : MvPoly n) : (0 : MvPoly n) + f = f := by
  apply ext; intro m; rw [coeff_add, coeff_zero, Rat.zero_add]

theorem add_zero {n : Nat} (f : MvPoly n) : f + (0 : MvPoly n) = f := by
  apply ext; intro m; rw [coeff_add, coeff_zero, Rat.add_zero]

theorem sub_eq_add_neg {n : Nat} (f g : MvPoly n) : f - g = f + (-g) := rfl

theorem add_neg_cancel {n : Nat} (f : MvPoly n) : f + (-f) = 0 := by
  apply ext; intro m; rw [coeff_add, coeff_neg, coeff_zero, Rat.add_neg_cancel]

theorem sub_self {n : Nat} (f : MvPoly n) : f - f = 0 :=
  add_neg_cancel f

theorem mul_comm {n : Nat} (f g : MvPoly n) : f * g = g * f :=
  mk_eq_iff.mpr (SparseAssoc.mulList_comm f.sorted f.nonzero g.sorted g.nonzero)

theorem mul_assoc {n : Nat} (f g h : MvPoly n) : (f * g) * h = f * (g * h) :=
  mk_eq_iff.mpr (SparseAssoc.mulList_assoc g.sorted g.nonzero h.sorted h.nonzero)

theorem zero_mul {n : Nat} (f : MvPoly n) : (0 : MvPoly n) * f = 0 := rfl

theorem mul_zero {n : Nat} (f : MvPoly n) : f * (0 : MvPoly n) = 0 :=
  mk_eq_iff.mpr (SparseAssoc.mulList_nil_right f.terms)

theorem one_mul {n : Nat} (f : MvPoly n) : (1 : MvPoly n) * f = f := by
  apply mk_eq_iff.mpr
  have h1 : (1 : Rat) ≠ 0 := by decide
  change SparseAssoc.mulList (if (1 : Rat) = 0 then [] else [(Monomial.zero n, 1)]) f.terms = f.terms
  simp only [h1, ↓reduceIte]
  exact SparseAssoc.mulList_one_left f.terms

theorem mul_one {n : Nat} (f : MvPoly n) : f * (1 : MvPoly n) = f := by
  rw [mul_comm, one_mul]

theorem mul_add {n : Nat} (f g h : MvPoly n) : f * (g + h) = f * g + f * h :=
  mk_eq_iff.mpr (SparseAssoc.mulList_mergeAdd_right g.sorted g.nonzero h.sorted h.nonzero)

theorem add_mul {n : Nat} (f g h : MvPoly n) : (f + g) * h = f * h + g * h :=
  mk_eq_iff.mpr (SparseAssoc.mulList_mergeAdd_left f.sorted f.nonzero g.sorted g.nonzero h.sorted h.nonzero)

/-- Integral domain property for `MvPoly n`. -/
theorem mul_eq_zero {n : Nat} (f g : MvPoly n) : f * g = 0 ↔ f = 0 ∨ g = 0 := by
  rw [mk_eq_iff, mk_eq_iff, mk_eq_iff]
  exact SparseAssoc.mulList_eq_nil_iff f.sorted f.nonzero g.sorted g.nonzero

/-! ### Evaluation of `MvPoly n` -/

/-- Evaluate multivariate polynomial `f` at point `x : Fin n → Rat`. -/
def eval {n : Nat} (f : MvPoly n) (x : Fin n → Rat) : Rat :=
  SparseAssoc.evalList (fun m => Monomial.eval m x) f.terms

theorem eval_eq_sum {n : Nat} (f : MvPoly n) (x : Fin n → Rat) :
    f.eval x = (f.terms.map (fun (m, c) => c * Monomial.eval m x)).sum := rfl

@[simp]
theorem eval_zero {n : Nat} (x : Fin n → Rat) : (0 : MvPoly n).eval x = 0 := rfl

@[simp]
theorem eval_monomial {n : Nat} (m : Monomial n) (c : Rat) (x : Fin n → Rat) :
    (monomial m c).eval x = c * Monomial.eval m x :=
  SparseAssoc.evalList_singleton (fun m' => Monomial.eval m' x) m c

@[simp]
theorem eval_const {n : Nat} (c : Rat) (x : Fin n → Rat) :
    (const (n := n) c).eval x = c := by
  rw [const, eval_monomial, Monomial.eval_zero, Rat.mul_one]

@[simp]
theorem eval_one {n : Nat} (x : Fin n → Rat) : (1 : MvPoly n).eval x = 1 :=
  eval_const 1 x

@[simp]
theorem eval_var {n : Nat} (i : Fin n) (x : Fin n → Rat) :
    (var i).eval x = x i := by
  rw [var, eval_monomial, Monomial.eval_single, Rat.one_mul]

@[simp]
theorem eval_scale {n : Nat} (c : Rat) (f : MvPoly n) (x : Fin n → Rat) :
    (scale c f).eval x = c * f.eval x :=
  SparseAssoc.evalList_scaleList (fun m => Monomial.eval m x) c f.terms

@[simp]
theorem eval_add {n : Nat} (f g : MvPoly n) (x : Fin n → Rat) :
    (f + g).eval x = f.eval x + g.eval x :=
  SparseAssoc.evalList_mergeAdd (fun m => Monomial.eval m x) f.terms g.terms

@[simp]
theorem eval_neg {n : Nat} (f : MvPoly n) (x : Fin n → Rat) :
    (-f).eval x = -(f.eval x) :=
  SparseAssoc.evalList_negList (fun m => Monomial.eval m x) f.terms

@[simp]
theorem eval_sub {n : Nat} (f g : MvPoly n) (x : Fin n → Rat) :
    (f - g).eval x = f.eval x - g.eval x := by
  rw [sub_eq_add_neg, eval_add, eval_neg, Rat.sub_eq_add_neg]

@[simp]
theorem eval_mul {n : Nat} (f g : MvPoly n) (x : Fin n → Rat) :
    (f * g).eval x = f.eval x * g.eval x :=
  SparseAssoc.evalList_mulList (fun m => Monomial.eval m x) (fun a b => Monomial.eval_add a b x) f.terms g.terms

theorem eval_ofTerms {n : Nat} (ts : List (Monomial n × Rat)) (x : Fin n → Rat) :
    (ofTerms ts).eval x = (ts.map (fun (m, c) => c * Monomial.eval m x)).sum :=
  SparseAssoc.evalList_ofTermsList (fun m => Monomial.eval m x) ts

theorem eval_eq_zero_of_eq_zero {n : Nat} {f : MvPoly n} (h : f = 0) (x : Fin n → Rat) :
    f.eval x = 0 := by
  rw [h, eval_zero]

/-! ### Support, sparsity, and degree bounds for `MvPoly n` -/

theorem sparsity_zero (n : Nat) : (0 : MvPoly n).sparsity = 0 := rfl

theorem sparsity_eq_zero_iff {n : Nat} (f : MvPoly n) : f.sparsity = 0 ↔ f = 0 := by
  rw [sparsity, List.length_eq_zero_iff, mk_eq_iff]
  rfl

theorem sparsity_monomial_le {n : Nat} (m : Monomial n) (c : Rat) :
    (monomial m c).sparsity ≤ 1 := by
  unfold sparsity monomial SparseAssoc.singleton
  split <;> simp

theorem sparsity_const_le {n : Nat} (c : Rat) :
    (const (n := n) c).sparsity ≤ 1 :=
  sparsity_monomial_le (Monomial.zero n) c

theorem sparsity_var {n : Nat} (i : Fin n) :
    (var i).sparsity = 1 := by
  have h1 : (1 : Rat) ≠ 0 := by decide
  simp [sparsity, var, monomial, SparseAssoc.singleton, h1]

theorem sparsity_neg {n : Nat} (f : MvPoly n) : (-f).sparsity = f.sparsity :=
  SparseAssoc.length_negList f.terms

theorem sparsity_scale_le {n : Nat} (c : Rat) (f : MvPoly n) :
    (scale c f).sparsity ≤ f.sparsity :=
  SparseAssoc.length_scaleList_le c f.terms

theorem sparsity_add_le {n : Nat} (f g : MvPoly n) :
    (f + g).sparsity ≤ f.sparsity + g.sparsity :=
  SparseAssoc.length_mergeAdd_le f.terms g.terms

theorem sparsity_sub_le {n : Nat} (f g : MvPoly n) :
    (f - g).sparsity ≤ f.sparsity + g.sparsity := by
  simpa [sub_eq_add_neg, sparsity_neg] using sparsity_add_le f (-g)

theorem sparsity_mul_le {n : Nat} (f g : MvPoly n) :
    (f * g).sparsity ≤ f.sparsity * g.sparsity :=
  SparseAssoc.length_mulList_le f.terms g.terms

theorem support_neg {n : Nat} (f : MvPoly n) : (-f).support = f.support :=
  SparseAssoc.support_negList f.terms

theorem support_scale_subset {n : Nat} (c : Rat) (f : MvPoly n) :
    ∀ m ∈ (scale c f).support, m ∈ f.support :=
  SparseAssoc.support_scaleList_subset c f.terms

theorem support_add_subset {n : Nat} (f g : MvPoly n) :
    ∀ m ∈ (f + g).support, m ∈ f.support ∨ m ∈ g.support :=
  SparseAssoc.support_mergeAdd_subset f.terms g.terms

theorem support_sub_subset {n : Nat} (f g : MvPoly n) :
    ∀ m ∈ (f - g).support, m ∈ f.support ∨ m ∈ g.support := by
  intro m hm
  simpa [sub_eq_add_neg, support_neg] using support_add_subset f (-g) m hm

theorem support_mul_subset {n : Nat} (f g : MvPoly n) :
    ∀ m ∈ (f * g).support, ∃ a ∈ f.support, ∃ b ∈ g.support, m = a.add b :=
  SparseAssoc.support_mulList_subset f.terms g.terms

theorem degBounded_mono {n : Nat} {f : MvPoly n} {d₁ d₂ : Nat}
    (h : f.degBounded d₁) (hle : d₁ ≤ d₂) : f.degBounded d₂ :=
  fun m hm i => Nat.le_trans (h m hm i) hle

theorem degBounded_zero (n d : Nat) : (0 : MvPoly n).degBounded d := by
  intro m hm
  cases hm

theorem degBounded_const {n : Nat} (c : Rat) (d : Nat) :
    (const (n := n) c).degBounded d := by
  intro m hm i
  rw [mem_support_iff, coeff_const] at hm
  by_cases h0 : Monomial.zero n = m
  · subst h0
    simp
  · simp [h0] at hm

theorem degBounded_var {n : Nat} (i : Fin n) {d : Nat} (hd : 1 ≤ d) :
    (var i).degBounded d := by
  intro m hm j
  rw [mem_support_iff, coeff_var] at hm
  by_cases hs : Monomial.single n i = m
  · subst hs
    simp only [Monomial.get_single]
    split <;> omega
  · simp [hs] at hm

theorem degBounded_neg {n : Nat} {f : MvPoly n} {d : Nat}
    (hf : f.degBounded d) : (-f).degBounded d := by
  intro m hm i
  rw [support_neg] at hm
  exact hf m hm i

theorem degBounded_scale {n : Nat} (c : Rat) {f : MvPoly n} {d : Nat}
    (hf : f.degBounded d) : (scale c f).degBounded d :=
  fun m hm i => hf m (support_scale_subset c f m hm) i

theorem degBounded_add {n : Nat} {f g : MvPoly n} {d : Nat}
    (hf : f.degBounded d) (hg : g.degBounded d) : (f + g).degBounded d := by
  intro m hm i
  rcases support_add_subset f g m hm with h1 | h2
  · exact hf m h1 i
  · exact hg m h2 i

theorem degBounded_sub {n : Nat} {f g : MvPoly n} {d : Nat}
    (hf : f.degBounded d) (hg : g.degBounded d) : (f - g).degBounded d := by
  intro m hm i
  rcases support_sub_subset f g m hm with h1 | h2
  · exact hf m h1 i
  · exact hg m h2 i

theorem degBounded_mul {n : Nat} {f g : MvPoly n} {d₁ d₂ : Nat}
    (hf : f.degBounded d₁) (hg : g.degBounded d₂) : (f * g).degBounded (d₁ + d₂) := by
  intro m hm i
  rcases support_mul_subset f g m hm with ⟨a, ha, b, hb, rfl⟩
  rw [Monomial.get_add]
  exact Nat.add_le_add (hf a ha i) (hg b hb i)

end MvPoly

end VerifiedDifferentialTesting
