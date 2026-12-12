import VerifiedDifferentialTesting.Semantics.Syntax

/-!
# Operational Evaluation of Arithmetic Programs and SLPs (Roadmap M1 / T01)

Defines exact rational evaluation for:
1. `eval`: AST programs `Program n` on inputs `x : Fin n → Rat`.
2. `evalSLP`: straight-line programs `SLP n k`, returning all `k` register values.
3. `evalRootedSLP`: rooted straight-line programs `RootedSLP n`, returning the output register.

Proves `evalSLP_eq_eval_toProgram` and `evalRootedSLP_eq_eval_toProgram`, establishing
exact agreement between DAG/SLP execution and unfolded AST execution.
-/

namespace VerifiedDifferentialTesting.Semantics

/-- Evaluate an arithmetic program AST `P` at rational input assignment `x : Fin n → Rat`. -/
def eval {n : Nat} : Program n → (Fin n → Rat) → Rat
  | .const c, _ => c
  | .var i, x => x i
  | .add p q, x => eval p x + eval q x
  | .sub p q, x => eval p x - eval q x
  | .mul p q, x => eval p x * eval q x

@[simp]
theorem eval_const {n : Nat} (c : Rat) (x : Fin n → Rat) :
    eval (.const c) x = c := rfl

@[simp]
theorem eval_var {n : Nat} (i : Fin n) (x : Fin n → Rat) :
    eval (.var i) x = x i := rfl

@[simp]
theorem eval_add {n : Nat} (p q : Program n) (x : Fin n → Rat) :
    eval (.add p q) x = eval p x + eval q x := rfl

@[simp]
theorem eval_sub {n : Nat} (p q : Program n) (x : Fin n → Rat) :
    eval (.sub p q) x = eval p x - eval q x := rfl

@[simp]
theorem eval_mul {n : Nat} (p q : Program n) (x : Fin n → Rat) :
    eval (.mul p q) x = eval p x * eval q x := rfl

/-- Evaluate a single `SLPInstr` given input assignment `x` and prior register values `regs`. -/
def evalSLPInstr {n k : Nat} (x : Fin n → Rat) (regs : Fin k → Rat) : SLPInstr n k → Rat
  | .const c => c
  | .var i => x i
  | .add a b => regs a + regs b
  | .sub a b => regs a - regs b
  | .mul a b => regs a * regs b

/-- Evaluate a straight-line program `SLP n k` at input `x`, returning all `k` register values. -/
def evalSLP {n : Nat} : {k : Nat} → SLP n k → (Fin n → Rat) → (Fin k → Rat)
  | 0, .nil, _ => fun i => nomatch i
  | k + 1, .snoc prev instr, x =>
    let regs := evalSLP prev x
    let val := evalSLPInstr x regs instr
    fun i => if h : i.val < k then regs ⟨i.val, h⟩ else val

/-- Evaluate a rooted straight-line program at input `x` by reading its output register. -/
def evalRootedSLP {n : Nat} (S : RootedSLP n) (x : Fin n → Rat) : Rat :=
  evalSLP S.body x S.output

theorem evalSLPInstr_eq_eval_toProgram {n k : Nat} (instr : SLPInstr n k)
    (regs : Fin k → Rat) (env : Fin k → Program n) (x : Fin n → Rat)
    (hregs : ∀ j, regs j = eval (env j) x) :
    evalSLPInstr x regs instr = eval (instr.toProgram env) x := by
  cases instr with
  | const c => rfl
  | var i => rfl
  | add a b => simp [evalSLPInstr, SLPInstr.toProgram, hregs]
  | sub a b => simp [evalSLPInstr, SLPInstr.toProgram, hregs]
  | mul a b => simp [evalSLPInstr, SLPInstr.toProgram, hregs]

/-- Register-wise equivalence between SLP evaluation and unfolded AST evaluation. -/
theorem evalSLP_eq_eval_toProgram {n k : Nat} (S : SLP n k) (x : Fin n → Rat) (i : Fin k) :
    evalSLP S x i = eval (S.toProgram i) x := by
  induction S with
  | nil => exact nomatch i
  | snoc prev instr ih =>
    simp only [evalSLP, SLP.toProgram]
    split
    · rename_i h
      exact ih ⟨i.val, h⟩
    · exact evalSLPInstr_eq_eval_toProgram instr (evalSLP prev x) prev.toProgram x ih

/-- Evaluation of a rooted SLP agrees identically with evaluation of its unfolded AST. -/
theorem evalRootedSLP_eq_eval_toProgram {n : Nat} (S : RootedSLP n) (x : Fin n → Rat) :
    evalRootedSLP S x = eval S.toProgram x :=
  evalSLP_eq_eval_toProgram S.body x S.output

end VerifiedDifferentialTesting.Semantics
