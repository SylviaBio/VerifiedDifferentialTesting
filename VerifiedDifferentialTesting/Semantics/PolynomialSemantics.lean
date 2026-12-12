import VerifiedDifferentialTesting.Algebra.PolyCore
import VerifiedDifferentialTesting.Semantics.Evaluation

/-!
# Polynomial Semantics of Arithmetic Programs and SLPs (Roadmap Task T01)

Compiles arithmetic ASTs (`Program n`) and straight-line programs (`SLP n k`,
`RootedSLP n`) into canonical sparse multivariate polynomials `MvPoly n`, and proves
that rational evaluation of a program equals polynomial evaluation of its compiled
`MvPoly n`:
- `eval_eq_polynomial_eval`: `eval P x = (toMvPoly P).eval x`
- `toMvPolyRootedSLP_eq`: `toMvPolyRootedSLP S = toMvPoly S.toProgram`
- `evalRootedSLP_eq_polynomial_eval`: `evalRootedSLP S x = (toMvPolyRootedSLP S).eval x`
-/

namespace VerifiedDifferentialTesting.Semantics

/-- Compile an arithmetic program AST `Program n` into its canonical polynomial `MvPoly n`. -/
def toMvPoly {n : Nat} : Program n → MvPoly n
  | .const c => MvPoly.const c
  | .var i => MvPoly.var i
  | .add p q => toMvPoly p + toMvPoly q
  | .sub p q => toMvPoly p - toMvPoly q
  | .mul p q => toMvPoly p * toMvPoly q

@[simp]
theorem toMvPoly_const {n : Nat} (c : Rat) :
    toMvPoly (n := n) (.const c) = MvPoly.const c := rfl

@[simp]
theorem toMvPoly_var {n : Nat} (i : Fin n) :
    toMvPoly (.var i) = MvPoly.var i := rfl

@[simp]
theorem toMvPoly_add {n : Nat} (p q : Program n) :
    toMvPoly (.add p q) = toMvPoly p + toMvPoly q := rfl

@[simp]
theorem toMvPoly_sub {n : Nat} (p q : Program n) :
    toMvPoly (.sub p q) = toMvPoly p - toMvPoly q := rfl

@[simp]
theorem toMvPoly_mul {n : Nat} (p q : Program n) :
    toMvPoly (.mul p q) = toMvPoly p * toMvPoly q := rfl

/-- Compile a single `SLPInstr` into a polynomial given compiled polynomials for prior registers. -/
def toMvPolySLPInstr {n k : Nat} (regs : Fin k → MvPoly n) : SLPInstr n k → MvPoly n
  | .const c => MvPoly.const c
  | .var i => MvPoly.var i
  | .add a b => regs a + regs b
  | .sub a b => regs a - regs b
  | .mul a b => regs a * regs b

/-- Compile a straight-line program `SLP n k` into the `k`-tuple of canonical polynomials
for its registers. -/
def toMvPolySLP {n : Nat} : {k : Nat} → SLP n k → (Fin k → MvPoly n)
  | 0, .nil => fun i => nomatch i
  | k + 1, .snoc prev instr =>
    let regs := toMvPolySLP prev
    let out := toMvPolySLPInstr regs instr
    fun i => if h : i.val < k then regs ⟨i.val, h⟩ else out

/-- Compile a rooted straight-line program into the canonical polynomial of its output register. -/
def toMvPolyRootedSLP {n : Nat} (S : RootedSLP n) : MvPoly n :=
  toMvPolySLP S.body S.output

/-- **T01 (AST Polynomial Semantics)**: Exact evaluation of an arithmetic program AST `P`
at any rational point `x` equals evaluation of its compiled polynomial `toMvPoly P` at `x`. -/
theorem eval_eq_polynomial_eval {n : Nat} (P : Program n) (x : Fin n → Rat) :
    eval P x = (toMvPoly P).eval x := by
  induction P with
  | const c => simp
  | var i => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | sub p q ihp ihq => simp [ihp, ihq]
  | mul p q ihp ihq => simp [ihp, ihq]

theorem toMvPolySLPInstr_eq {n k : Nat} (instr : SLPInstr n k)
    (regs : Fin k → MvPoly n) (env : Fin k → Program n)
    (hregs : ∀ j, regs j = toMvPoly (env j)) :
    toMvPolySLPInstr regs instr = toMvPoly (instr.toProgram env) := by
  cases instr with
  | const c => rfl
  | var i => rfl
  | add a b => simp [toMvPolySLPInstr, SLPInstr.toProgram, hregs]
  | sub a b => simp [toMvPolySLPInstr, SLPInstr.toProgram, hregs]
  | mul a b => simp [toMvPolySLPInstr, SLPInstr.toProgram, hregs]

/-- Register-wise polynomial compilation of an SLP agrees with compiling its unfolded ASTs. -/
theorem toMvPolySLP_eq {n k : Nat} (S : SLP n k) (i : Fin k) :
    toMvPolySLP S i = toMvPoly (S.toProgram i) := by
  induction S with
  | nil => exact nomatch i
  | snoc prev instr ih =>
    simp only [toMvPolySLP, SLP.toProgram]
    split
    · rename_i h
      exact ih ⟨i.val, h⟩
    · exact toMvPolySLPInstr_eq instr (toMvPolySLP prev) prev.toProgram ih

/-- **T01 (SLP-to-AST Compilation Agreement)**: Compiling a rooted SLP directly produces
the exact same canonical polynomial as unfolding to an AST and compiling. -/
theorem toMvPolyRootedSLP_eq {n : Nat} (S : RootedSLP n) :
    toMvPolyRootedSLP S = toMvPoly S.toProgram :=
  toMvPolySLP_eq S.body S.output

/-- Register-wise SLP evaluation agrees with polynomial evaluation of compiled registers. -/
theorem evalSLP_eq_polynomial_eval {n k : Nat} (S : SLP n k) (x : Fin n → Rat) (i : Fin k) :
    evalSLP S x i = (toMvPolySLP S i).eval x := by
  rw [evalSLP_eq_eval_toProgram, eval_eq_polynomial_eval, toMvPolySLP_eq]

/-- **T01 (Rooted SLP Polynomial Semantics)**: Exact evaluation of a rooted SLP `S` at any
rational point `x` equals evaluation of its compiled polynomial `toMvPolyRootedSLP S` at `x`. -/
theorem evalRootedSLP_eq_polynomial_eval {n : Nat} (S : RootedSLP n) (x : Fin n → Rat) :
    evalRootedSLP S x = (toMvPolyRootedSLP S).eval x :=
  evalSLP_eq_polynomial_eval S.body x S.output

end VerifiedDifferentialTesting.Semantics
