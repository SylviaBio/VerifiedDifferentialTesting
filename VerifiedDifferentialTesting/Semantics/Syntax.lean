import Init.Data.Rat.Lemmas

/-!
# Syntax of Arithmetic Programs and Straight-Line Programs (Roadmap M1 / T01)

Defines:
1. `Program n`: finite arithmetic expression trees (ASTs) over `n` rational variables
   with constants, variables, addition, subtraction, and multiplication.
2. `SLPInstr n k`, `SLP n m`, and `RootedSLP n`: straight-line programs (DAGs) with
   shared intermediate registers, where instruction `j` may only reference registers `< j`.
3. `SLP.toProgram` and `RootedSLP.toProgram`: unfolding DAGs into equivalent `Program n`
   ASTs so both representations share a unified polynomial semantics and PIT theory.
-/

namespace VerifiedDifferentialTesting.Semantics

/-- Finite arithmetic expression tree (AST) over `n` rational variables. -/
inductive Program (n : Nat) : Type where
  | const (c : Rat) : Program n
  | var (i : Fin n) : Program n
  | add (p q : Program n) : Program n
  | sub (p q : Program n) : Program n
  | mul (p q : Program n) : Program n
  deriving DecidableEq, Repr

/-- A single straight-line program instruction over `n` input variables referencing
at most `k` previously computed registers. -/
inductive SLPInstr (n : Nat) (k : Nat) : Type where
  | const (c : Rat)
  | var (i : Fin n)
  | add (a b : Fin k)
  | sub (a b : Fin k)
  | mul (a b : Fin k)
  deriving DecidableEq, Repr

/-- A straight-line program with `n` inputs and `m` instructions;
each instruction at index `j` may only reference previous registers `< j`. -/
inductive SLP (n : Nat) : Nat → Type where
  | nil : SLP n 0
  | snoc {k : Nat} (prev : SLP n k) (instr : SLPInstr n k) : SLP n (k + 1)

/-- A straight-line program equipped with a designated output register. -/
structure RootedSLP (n : Nat) where
  len : Nat
  body : SLP n len
  output : Fin len

/-- Unfold a single `SLPInstr` into an AST given ASTs for all previous registers. -/
def SLPInstr.toProgram {n k : Nat} (env : Fin k → Program n) : SLPInstr n k → Program n
  | .const c => .const c
  | .var i => .var i
  | .add a b => .add (env a) (env b)
  | .sub a b => .sub (env a) (env b)
  | .mul a b => .mul (env a) (env b)

/-- Unfold an `SLP n k` into the `k`-tuple of ASTs representing its registers. -/
def SLP.toProgram {n : Nat} : {k : Nat} → SLP n k → (Fin k → Program n)
  | 0, .nil => fun i => nomatch i
  | k + 1, .snoc prev instr =>
    let env := prev.toProgram
    let out := instr.toProgram env
    fun i => if h : i.val < k then env ⟨i.val, h⟩ else out

/-- Unfold a `RootedSLP n` into its output `Program n` AST. -/
def RootedSLP.toProgram {n : Nat} (S : RootedSLP n) : Program n :=
  S.body.toProgram S.output

@[simp]
theorem SLP.toProgram_snoc_lt {n k : Nat} (prev : SLP n k) (instr : SLPInstr n k)
    (i : Fin (k + 1)) (h : i.val < k) :
    (SLP.snoc prev instr).toProgram i = prev.toProgram ⟨i.val, h⟩ := by
  simp [SLP.toProgram, h]

@[simp]
theorem SLP.toProgram_snoc_last {n k : Nat} (prev : SLP n k) (instr : SLPInstr n k) :
    (SLP.snoc prev instr).toProgram (Fin.last k) = instr.toProgram prev.toProgram := by
  simp [SLP.toProgram]

end VerifiedDifferentialTesting.Semantics
