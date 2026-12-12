import VerifiedDifferentialTesting.Algebra.PolyCore
import VerifiedDifferentialTesting.Semantics.PolynomialSemantics

/-!
# Sparsity and Degree Closure of Difference Polynomials (Roadmap Task T03)

Defines bounded-degree sparse polynomials (`MvPoly.IsBoundedSparse`) and programs
(`Algebra.IsBoundedSparse`, `Algebra.IsBoundedSparseSLP`), and proves:
- `IsBoundedSparse_zero`: `(0 : MvPoly n).IsBoundedSparse d s` for all `d, s`.
- `MvPoly.IsBoundedSparse.mono` / `Algebra.IsBoundedSparse.mono`: monotonicity in `d` and `s`.
- `diff_sparsity_le`: `(f - g).sparsity ≤ 2 * s` when `f.sparsity ≤ s` and `g.sparsity ≤ s`.
- `diff_degBounded`: `(f - g).degBounded d` when `f.degBounded d` and `g.degBounded d`.
- `diff_isBoundedSparse`: `(f - g).IsBoundedSparse d (2 * s)`.
- `program_diff_isBoundedSparse`:
  `(Semantics.toMvPoly P - Semantics.toMvPoly Q).IsBoundedSparse d (2 * s)`.
- `slp_diff_isBoundedSparse`:
  `(Semantics.toMvPolyRootedSLP S₁ - Semantics.toMvPolyRootedSLP S₂).IsBoundedSparse d (2 * s)`.
-/

namespace VerifiedDifferentialTesting

/-- A canonical multivariate polynomial `f : MvPoly n` is `(d, s)`-bounded-sparse iff
every monomial in its support has individual-variable degree `≤ d` and it has at most
`s` nonzero terms. -/
def MvPoly.IsBoundedSparse {n : Nat} (f : MvPoly n) (d s : Nat) : Prop :=
  f.degBounded d ∧ f.sparsity ≤ s

/-- The zero polynomial is `(d, s)`-bounded-sparse for all `d` and `s`. -/
theorem MvPoly.IsBoundedSparse_zero {n : Nat} (d s : Nat) :
    (0 : MvPoly n).IsBoundedSparse d s :=
  ⟨MvPoly.degBounded_zero n d, by rw [MvPoly.sparsity_zero]; exact Nat.zero_le s⟩

/-- Monotonicity of `MvPoly.IsBoundedSparse` in both degree bound `d` and sparsity bound `s`. -/
theorem MvPoly.IsBoundedSparse.mono {n d d' s s' : Nat} {f : MvPoly n}
    (hf : f.IsBoundedSparse d s) (hd : d ≤ d') (hs : s ≤ s') :
    f.IsBoundedSparse d' s' :=
  ⟨MvPoly.degBounded_mono hf.1 hd, Nat.le_trans hf.2 hs⟩

namespace Algebra

open VerifiedDifferentialTesting.Semantics

/-- An arithmetic program `P : Program n` is `(d, s)`-bounded-sparse iff its compiled
canonical polynomial `toMvPoly P` is `(d, s)`-bounded-sparse. -/
def IsBoundedSparse {n : Nat} (P : Program n) (d s : Nat) : Prop :=
  (Semantics.toMvPoly P).IsBoundedSparse d s

/-- A rooted straight-line program `S : RootedSLP n` is `(d, s)`-bounded-sparse iff its
compiled canonical polynomial `toMvPolyRootedSLP S` is `(d, s)`-bounded-sparse. -/
def IsBoundedSparseSLP {n : Nat} (S : RootedSLP n) (d s : Nat) : Prop :=
  (Semantics.toMvPolyRootedSLP S).IsBoundedSparse d s

/-- The zero polynomial is `(d, s)`-bounded-sparse for all `d` and `s`. -/
theorem IsBoundedSparse_zero {n : Nat} (d s : Nat) :
    (0 : MvPoly n).IsBoundedSparse d s :=
  MvPoly.IsBoundedSparse_zero d s

/-- Monotonicity of `Algebra.IsBoundedSparse` in both degree bound `d` and sparsity bound `s`. -/
theorem IsBoundedSparse.mono {n d d' s s' : Nat} {P : Program n}
    (hP : IsBoundedSparse P d s) (hd : d ≤ d') (hs : s ≤ s') :
    IsBoundedSparse P d' s' :=
  MvPoly.IsBoundedSparse.mono hP hd hs

/-- **T03 (Difference Sparsity Bound)**: If `f` and `g` each have at most `s` nonzero
monomials, then `f - g` has at most `2 * s` nonzero monomials. -/
theorem diff_sparsity_le {n s : Nat} (f g : MvPoly n)
    (hf : f.sparsity ≤ s) (hg : g.sparsity ≤ s) :
    (f - g).sparsity ≤ 2 * s := by
  have hsub := MvPoly.sparsity_sub_le f g
  omega

/-- **T03 (Difference Degree Bound)**: If `f` and `g` both have individual-variable degree
at most `d`, then so does `f - g`. -/
theorem diff_degBounded {n d : Nat} (f g : MvPoly n)
    (hf : f.degBounded d) (hg : g.degBounded d) :
    (f - g).degBounded d :=
  MvPoly.degBounded_sub hf hg

/-- **T03 (Polynomial Difference Bounded-Sparsity Closure)**: The difference of two
`(d, s)`-bounded-sparse polynomials is `(d, 2 * s)`-bounded-sparse. -/
theorem diff_isBoundedSparse {n d s : Nat} (f g : MvPoly n)
    (hf : f.IsBoundedSparse d s) (hg : g.IsBoundedSparse d s) :
    (f - g).IsBoundedSparse d (2 * s) :=
  ⟨diff_degBounded f g hf.1 hg.1, diff_sparsity_le f g hf.2 hg.2⟩

/-- **T03 (Program Difference Bounded-Sparsity Closure)**: The difference polynomial of
two `(d, s)`-bounded-sparse arithmetic programs is `(d, 2 * s)`-bounded-sparse. -/
theorem program_diff_isBoundedSparse {n d s : Nat} (P Q : Program n)
    (hP : IsBoundedSparse P d s) (hQ : IsBoundedSparse Q d s) :
    (Semantics.toMvPoly P - Semantics.toMvPoly Q).IsBoundedSparse d (2 * s) :=
  diff_isBoundedSparse (Semantics.toMvPoly P) (Semantics.toMvPoly Q) hP hQ

/-- **T03 (SLP Difference Bounded-Sparsity Closure)**: The difference polynomial of
two `(d, s)`-bounded-sparse rooted straight-line programs is `(d, 2 * s)`-bounded-sparse. -/
theorem slp_diff_isBoundedSparse {n d s : Nat} (S₁ S₂ : RootedSLP n)
    (h₁ : IsBoundedSparseSLP S₁ d s) (h₂ : IsBoundedSparseSLP S₂ d s) :
    (Semantics.toMvPolyRootedSLP S₁ - Semantics.toMvPolyRootedSLP S₂).IsBoundedSparse d (2 * s) :=
  diff_isBoundedSparse (Semantics.toMvPolyRootedSLP S₁) (Semantics.toMvPolyRootedSLP S₂) h₁ h₂

end Algebra

end VerifiedDifferentialTesting
