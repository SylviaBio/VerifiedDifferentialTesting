import VerifiedDifferentialTesting.Verification.DifferentialTesting
import VerifiedDifferentialTesting.HittingSet.Completeness

/-!
# Total Correctness of Deterministic Differential Testing Verifiers (Roadmap Tasks T15a–T15d)

Connects the executable differential testing verifiers (`verifyEquivalence`,
`verifyEquivalenceBudgeted`, `verifyEquivalenceSLP`) to the semantic equivalence relation
(`ProgramEquivalent`, `SLPEquivalent`) via the static analysis soundness theorem (T13),
computable generator correctness (T14), and universal hitting-set completeness (T10 / P0):

- **T15a (`verifyEquivalence_equivalent_sound`)**:
  `verifyEquivalence P Q = .equivalent → Semantics.ProgramEquivalent P Q`
- **T15b (`verifyEquivalence_notEquivalent_sound`)**:
  `verifyEquivalence P Q = .notEquivalent x a b → a = eval P x ∧ b = eval Q x ∧ a ≠ b ∧ ¬ ProgramEquivalent P Q`
- **T15c (`verifyEquivalence_never_unknown`, `verifyEquivalence_complete`, `verifyEquivalence_total`)**:
  The unbounded verifier always terminates (kernel-checked by structural recursion), never
  returns `.unknown`, and returns `.equivalent` iff `ProgramEquivalent P Q`.
- **T15d (`verifyEquivalenceBudgeted_equivalent_sound`, `verifyEquivalenceBudgeted_notEquivalent_sound`)**:
  The resource-budgeted verifier is completely sound whenever it returns `.equivalent` or
  `.notEquivalent` (never falsely certifies equivalence after budget exhaustion).
- **SLP / DAG Counterparts (`verifyEquivalenceSLP_complete`, `verifyEquivalenceSLP_total`)**:
  Exact total correctness for rooted straight-line programs without unfolding shared DAGs.

Zero external dependencies: pure Lean 4.36.0 (`Init` and `Std`).
-/

namespace VerifiedDifferentialTesting.Verification

open VerifiedDifferentialTesting.Semantics
open VerifiedDifferentialTesting.HittingSet

/-! ## Section 1: AST Verifier Total Correctness (T15a–T15c) -/

/-- **T15a (Soundness of `.equivalent`)**:
    If `verifyEquivalence P Q` returns `.equivalent`, then `P` and `Q` are semantically
    equivalent on all of `Rat^n`. -/
theorem verifyEquivalence_equivalent_sound {n : Nat} (P Q : Semantics.Program n)
    (h : verifyEquivalence P Q = .equivalent) :
    Semantics.ProgramEquivalent P Q := by
  unfold verifyEquivalence at h
  have hall := (scanPoints_eq_equivalent_iff (Semantics.eval P) (Semantics.eval Q) _).mp h
  rw [HittingSet.differential_testing_complete P Q
    (combinedBounds_sound_left P Q) (combinedBounds_sound_right P Q)]
  intro x hx
  exact hall x (mem_generateHittingSet_iff.mpr hx)

/-- **T15b (Soundness of `.notEquivalent`)**:
    If `verifyEquivalence P Q` returns `.notEquivalent x a b`, then `a = eval P x`,
    `b = eval Q x`, `a ≠ b`, and `¬ ProgramEquivalent P Q`. -/
theorem verifyEquivalence_notEquivalent_sound {n : Nat} (P Q : Semantics.Program n)
    (x : Fin n → Rat) (a b : Rat)
    (h : verifyEquivalence P Q = .notEquivalent x a b) :
    a = Semantics.eval P x ∧ b = Semantics.eval Q x ∧ a ≠ b ∧
      ¬ Semantics.ProgramEquivalent P Q := by
  unfold verifyEquivalence at h
  rcases scanPoints_notEquivalent_sound (Semantics.eval P) (Semantics.eval Q) _ x a b h
    with ⟨_, ha, hb, hne⟩
  refine ⟨ha, hb, hne, ?_⟩
  intro heq
  apply hne
  rw [ha, hb]
  exact heq x

/-- **T15c (Never Unknown)**:
    The unbounded verifier `verifyEquivalence` never returns `.unknown`. -/
theorem verifyEquivalence_never_unknown {n : Nat} (P Q : Semantics.Program n) (msg : String) :
    verifyEquivalence P Q ≠ .unknown msg := by
  unfold verifyEquivalence
  exact scanPoints_ne_unknown (Semantics.eval P) (Semantics.eval Q) _ msg

/-- **T15c (Completeness & Soundness Biconditional)**:
    `verifyEquivalence P Q = .equivalent` iff `P` and `Q` are semantically equivalent. -/
theorem verifyEquivalence_complete {n : Nat} (P Q : Semantics.Program n) :
    verifyEquivalence P Q = .equivalent ↔ Semantics.ProgramEquivalent P Q := by
  constructor
  · exact verifyEquivalence_equivalent_sound P Q
  · intro heq
    unfold verifyEquivalence
    exact (scanPoints_eq_equivalent_iff (Semantics.eval P) (Semantics.eval Q) _).mpr
      (fun x _ => heq x)

/-- **T15c (Total Correctness — Definite Sound & Complete Classification)**:
    For every pair of arithmetic programs `P, Q : Program n`, `verifyEquivalence P Q`
    terminates and returns either `.equivalent` (with `ProgramEquivalent P Q`) or
    `.notEquivalent x a b` (with verified counterexample witness `x`). -/
theorem verifyEquivalence_total {n : Nat} (P Q : Semantics.Program n) :
    (verifyEquivalence P Q = .equivalent ∧ Semantics.ProgramEquivalent P Q) ∨
      (∃ x a b,
        verifyEquivalence P Q = .notEquivalent x a b ∧
        a = Semantics.eval P x ∧
        b = Semantics.eval Q x ∧
        a ≠ b ∧
        ¬ Semantics.ProgramEquivalent P Q) := by
  cases hv : verifyEquivalence P Q with
  | equivalent =>
    exact Or.inl ⟨rfl, verifyEquivalence_equivalent_sound P Q hv⟩
  | notEquivalent x a b =>
    rcases verifyEquivalence_notEquivalent_sound P Q x a b hv with ⟨ha, hb, hne, hneq⟩
    exact Or.inr ⟨x, a, b, rfl, ha, hb, hne, hneq⟩
  | unknown msg =>
    exact absurd hv (verifyEquivalence_never_unknown P Q msg)

/-! ## Section 2: Budgeted Verifier Soundness / Safety (T15d) -/

/-- **T15d (Budgeted Verifier Soundness for `.equivalent`)**:
    Whenever `verifyEquivalenceBudgeted budget P Q` returns `.equivalent`, all hitting-set
    points were exhaustively verified within budget and `P` and `Q` are semantically equivalent. -/
theorem verifyEquivalenceBudgeted_equivalent_sound {n : Nat} (budget : ResourceBudget)
    (P Q : Semantics.Program n)
    (h : verifyEquivalenceBudgeted budget P Q = .equivalent) :
    Semantics.ProgramEquivalent P Q := by
  unfold verifyEquivalenceBudgeted at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · have hall := scanPointsBudgeted_equivalent_sound (Semantics.eval P) (Semantics.eval Q)
        budget.maxQueries _ h
      rw [HittingSet.differential_testing_complete P Q
        (combinedBounds_sound_left P Q) (combinedBounds_sound_right P Q)]
      intro x hx
      exact hall x (mem_generateHittingSet_iff.mpr hx)

/-- **T15d (Budgeted Verifier Soundness for `.notEquivalent`)**:
    Whenever `verifyEquivalenceBudgeted budget P Q` returns `.notEquivalent x a b`,
    `x` is a genuine distinguishing counterexample proving `¬ ProgramEquivalent P Q`. -/
theorem verifyEquivalenceBudgeted_notEquivalent_sound {n : Nat} (budget : ResourceBudget)
    (P Q : Semantics.Program n) (x : Fin n → Rat) (a b : Rat)
    (h : verifyEquivalenceBudgeted budget P Q = .notEquivalent x a b) :
    a = Semantics.eval P x ∧ b = Semantics.eval Q x ∧ a ≠ b ∧
      ¬ Semantics.ProgramEquivalent P Q := by
  unfold verifyEquivalenceBudgeted at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · rcases scanPointsBudgeted_notEquivalent_sound (Semantics.eval P) (Semantics.eval Q)
        budget.maxQueries _ x a b h with ⟨_, ha, hb, hne⟩
      refine ⟨ha, hb, hne, ?_⟩
      intro heq
      apply hne
      rw [ha, hb]
      exact heq x

/-! ## Section 3: Rooted SLP / DAG Verifier Total Correctness -/

/-- Soundness of `.equivalent` for the rooted SLP verifier `verifyEquivalenceSLP`. -/
theorem verifyEquivalenceSLP_equivalent_sound {n : Nat} (S₁ S₂ : Semantics.RootedSLP n)
    (h : verifyEquivalenceSLP S₁ S₂ = .equivalent) :
    Semantics.SLPEquivalent S₁ S₂ := by
  unfold verifyEquivalenceSLP at h
  have hall :=
    (scanPoints_eq_equivalent_iff (Semantics.evalRootedSLP S₁) (Semantics.evalRootedSLP S₂) _).mp h
  rcases combinedBoundsSLP_sound S₁ S₂ with ⟨hS₁, hS₂⟩
  rw [HittingSet.slp_differential_testing_complete S₁ S₂ hS₁ hS₂]
  intro x hx
  exact hall x (mem_generateHittingSet_iff.mpr hx)

/-- Soundness of `.notEquivalent` for the rooted SLP verifier `verifyEquivalenceSLP`. -/
theorem verifyEquivalenceSLP_notEquivalent_sound {n : Nat} (S₁ S₂ : Semantics.RootedSLP n)
    (x : Fin n → Rat) (a b : Rat)
    (h : verifyEquivalenceSLP S₁ S₂ = .notEquivalent x a b) :
    a = Semantics.evalRootedSLP S₁ x ∧ b = Semantics.evalRootedSLP S₂ x ∧ a ≠ b ∧
      ¬ Semantics.SLPEquivalent S₁ S₂ := by
  unfold verifyEquivalenceSLP at h
  rcases scanPoints_notEquivalent_sound
      (Semantics.evalRootedSLP S₁) (Semantics.evalRootedSLP S₂) _ x a b h
    with ⟨_, ha, hb, hne⟩
  refine ⟨ha, hb, hne, ?_⟩
  intro heq
  apply hne
  rw [ha, hb]
  exact heq x

/-- `verifyEquivalenceSLP` never returns `.unknown`. -/
theorem verifyEquivalenceSLP_never_unknown {n : Nat} (S₁ S₂ : Semantics.RootedSLP n)
    (msg : String) :
    verifyEquivalenceSLP S₁ S₂ ≠ .unknown msg := by
  unfold verifyEquivalenceSLP
  exact scanPoints_ne_unknown (Semantics.evalRootedSLP S₁) (Semantics.evalRootedSLP S₂) _ msg

/-- **Total Completeness for Rooted SLPs**:
    `verifyEquivalenceSLP S₁ S₂ = .equivalent` iff `SLPEquivalent S₁ S₂`. -/
theorem verifyEquivalenceSLP_complete {n : Nat} (S₁ S₂ : Semantics.RootedSLP n) :
    verifyEquivalenceSLP S₁ S₂ = .equivalent ↔ Semantics.SLPEquivalent S₁ S₂ := by
  constructor
  · exact verifyEquivalenceSLP_equivalent_sound S₁ S₂
  · intro heq
    unfold verifyEquivalenceSLP
    exact (scanPoints_eq_equivalent_iff
      (Semantics.evalRootedSLP S₁) (Semantics.evalRootedSLP S₂) _).mpr (fun x _ => heq x)

/-- **Total Correctness for Rooted SLPs**:
    For every pair of rooted straight-line programs `S₁, S₂ : RootedSLP n`,
    `verifyEquivalenceSLP S₁ S₂` terminates and returns either `.equivalent` (with
    `SLPEquivalent S₁ S₂`) or `.notEquivalent x a b` (with verified distinguishing witness `x`). -/
theorem verifyEquivalenceSLP_total {n : Nat} (S₁ S₂ : Semantics.RootedSLP n) :
    (verifyEquivalenceSLP S₁ S₂ = .equivalent ∧ Semantics.SLPEquivalent S₁ S₂) ∨
      (∃ x a b,
        verifyEquivalenceSLP S₁ S₂ = .notEquivalent x a b ∧
        a = Semantics.evalRootedSLP S₁ x ∧
        b = Semantics.evalRootedSLP S₂ x ∧
        a ≠ b ∧
        ¬ Semantics.SLPEquivalent S₁ S₂) := by
  cases hv : verifyEquivalenceSLP S₁ S₂ with
  | equivalent =>
    exact Or.inl ⟨rfl, verifyEquivalenceSLP_equivalent_sound S₁ S₂ hv⟩
  | notEquivalent x a b =>
    rcases verifyEquivalenceSLP_notEquivalent_sound S₁ S₂ x a b hv with ⟨ha, hb, hne, hneq⟩
    exact Or.inr ⟨x, a, b, rfl, ha, hb, hne, hneq⟩
  | unknown msg =>
    exact absurd hv (verifyEquivalenceSLP_never_unknown S₁ S₂ msg)

end VerifiedDifferentialTesting.Verification
