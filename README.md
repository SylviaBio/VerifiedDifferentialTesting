# VerifiedDifferentialTesting — Provably Complete Differential Testing via Polynomial Identity Testing (Lean 4.36.0)

**基于多项式恒等测试（PIT）的可证明完备差分测试**

A **zero-dependency Lean 4.36.0** formalization and exact-rational Python reference implementation of provably complete deterministic differential testing for bounded-sparse and variable-partitioned depth-4 arithmetic programs over $\mathbb{Q}$.

---

## Overview & Verification Summary

Standard differential testing can refute equivalence by finding a counterexample, but passing finitely many ad-hoc or random tests never proves semantic equivalence. This repository mechanizes the complete derivation chain from [`verified_differential_testing_roadmap.md`](verified_differential_testing_roadmap.md) (**P0–P5**, all **23 roadmap tasks `T01`–`T20`**, including `T11B` and `T19a`–`T19c`):

$$\text{Program Semantics (P1)} \Longrightarrow \text{PIT Reduction} \Longrightarrow \text{Deterministic Hitting Set (P2–P3)} \Longrightarrow \text{Verified Tool \& Certificates (P4)} \Longrightarrow \text{Structured Depth-4 Extension (P5)}.$$

| Metric | Verified Value |
|---|---|
| Lean Toolchain | `leanprover/lean4:v4.36.0` (`autoImplicit = false`, `relaxedAutoImplicit = false`) |
| External Lean Dependencies | **0** (`lake-manifest.json`: `"packages": []`; pure `Init` + `Std`) |
| Lean 4 Codebase | **28 `.lean` files**, **13,575 lines** (library + kernel-checked tests `E01`–`E08` & regressions) |
| Build Status | `lake build VerifiedDifferentialTesting Tests` — **59 jobs, 0 errors, 0 warnings** |
| Forbidden Constructs | **0 `sorry`**, **0 `admit`**, **0 custom `axiom`**, **0 `native_decide`** |
| Axiom Footprint (`#print axioms`) | Standard axioms only (`[propext, Quot.sound]` or `[propext, Classical.choice, Quot.sound]`) |
| Python Reference Artifact | **10 `.py` files**, **4,469 lines** (`fractions.Fraction` exact arithmetic) |
| Python Test Suite | `pytest experiments/tests/test_vdt.py -v` — **22/22 passed** (0.43 s) |
| Full Delivery Report | [`docs/task_delivery_report.md`](docs/task_delivery_report.md) |

### What Is Proved

1. **P1 — Program-to-PIT Reduction (`T01`–`T03`)**: Exact rational operational semantics and canonical sparse polynomial compilation (`MvPoly n`) for both arithmetic expression trees (`Program n`) and shared straight-line DAGs (`RootedSLP n`), bidirectional equivalence reduction over $\mathbb{Q}$, and difference sparsity/degree closure ($\operatorname{sparsity}(D) \le 2s$, $\deg_{x_i}(D) \le d$).
2. **P2 & P0 — Deterministic Sparse Hitting Set & Root Theorem (`T04`–`T10`)**: Base-$(d+1)$ Kronecker monomial encoding, distinct prime divisor bounds, universal prime-list separation, non-zero-preserving modular variable substitution, Vandermonde invertibility, univariate sparse PIT (plus a purely algebraic proof of Descartes' rule of signs over $\mathbb{Q}$), and the Root Theorem:
   $$\forall P, Q \in \mathcal{C}_{n,d,s},\quad P \equiv Q \iff \forall x \in H_{n,d,s},\ \operatorname{eval}(P, x) = \operatorname{eval}(Q, x).$$
3. **P3 — Cardinality, Encoding Bit-Length & Lower Bound (`T11`, `T11B`, `T12`)**:
   - Exact and polynomial cardinality upper bound: $|H_{n,d,s}| = 2s K \le 4 s^3 n \cdot \operatorname{bitWidth}(d) + 2s$, with deduplication never increasing size.
   - Elementary Chebyshev-style prime bound $p_{\max} \le 8 K (\operatorname{bitWidth}(K) + 1)$, exact per-coordinate and total encoding bit-length bounds polynomial in $(n, s, \operatorname{bitWidth}(d))$, and an abstract `CostModel` decomposition separating analysis, generation, evaluation, and comparison costs.
   - Exact Gaussian-elimination nullspace construction over $\mathbb{Q}$ proving the universal non-adaptive lower bound $|H| \ge \min(2s, (d+1)^n)$.
4. **P4 — End-to-End Verified Tool & Independent Certificate Checkers (`T13`–`T16`)**: Sound compositional AST and $O(k)$ DAG/SLP static analysis (`inferBounds`, `inferBoundsRootedSLP`), fast iterative-modular hitting-set generator (`generateHittingSet_eq`), total correctness of unbounded and resource-budgeted verifiers (`verifyEquivalence`, `verifyEquivalenceSLP`, `verifyEquivalenceBudgeted`), and kernel-verified independent Boolean certificate checkers (`checkEq`, `checkNeq`) with explicit TCB isolation.
5. **P5 — Structured Depth-4 Extension (`T17`–`T20`)**: Simultaneous black-box product hitting set (`prodHittingSet`), inductive Hamming-ball elimination and $k=2$ factor proportionality for sums of $k$ products over disjoint variables, structure-preserving block substitution, and the structured universal hitting set `structuredHittingSet m b d s k` for variable-partitioned depth-4 circuits (`BlockSumOfProducts`), avoiding the $s^m$ expansion blowup with size $\operatorname{poly}(m, b, s, \log(d+1))$ for every constant $k = O(1)$.

---

## Repository Directory Layout

```text
.
├── lean-toolchain                          # leanprover/lean4:v4.36.0
├── lakefile.toml                           # Lean libraries: VerifiedDifferentialTesting, Tests
├── lake-manifest.json                      # Zero external dependencies ("packages": [])
├── README.md                               # This file
├── verified_differential_testing_roadmap.md # Research roadmap (P0–P5, T01–T20)
├── VerifiedDifferentialTesting.lean        # Root library import (37 lines)
├── VerifiedDifferentialTesting/
│   ├── MainTheorem.lean                    # Top-level P0–P5 exported theorems (94 lines)
│   ├── Algebra/
│   │   ├── PolyCore.lean                   # Canonical UniPoly & MvPoly over Rat (2,622 lines)
│   │   ├── Sparsity.lean                   # T03: Bounded-sparse closure (102 lines)
│   │   ├── Kronecker.lean                  # T04: Base-(d+1) encoding & bitWidth (247 lines)
│   │   ├── PrimeSeparation.lean            # T05–T06: Primality, divisor bounds, Chebyshev bound (1,528 lines)
│   │   ├── Substitution.lean               # T07: Modular Kronecker substitution (276 lines)
│   │   ├── Vandermonde.lean                # T08: Vandermonde invertibility & determinant (540 lines)
│   │   └── LinearNullspace.lean            # T12: Gaussian elimination nullspace over Rat (153 lines)
│   ├── Semantics/
│   │   ├── Syntax.lean                     # T01: Program n (AST) & RootedSLP n (DAG) (79 lines)
│   │   ├── Evaluation.lean                 # T01: Exact rational eval & evalRootedSLP (93 lines)
│   │   ├── PolynomialSemantics.lean        # T01: Polynomial compilation & agreement (118 lines)
│   │   └── Equivalence.lean                # T02: Multivariate vanishing & PIT reduction (292 lines)
│   ├── HittingSet/
│   │   ├── Univariate.lean                 # T09: Vandermonde PIT & algebraic Descartes rule (1,074 lines)
│   │   ├── Multivariate.lean               # T10: Universal hitting set H_{n,d,s} (90 lines)
│   │   ├── Completeness.lean               # T10 / P0: Completeness & Root Theorem P0 (159 lines)
│   │   ├── UpperBound.lean                 # T11: Cardinality bounds & deduplication (230 lines)
│   │   ├── EncodingComplexity.lean         # T11B: pMax, bit-lengths, abstract CostModel (421 lines)
│   │   └── LowerBound.lean                 # T12: Universal lower bound min(2s, (d+1)^n) (470 lines)
│   ├── Verification/
│   │   ├── StaticAnalysis.lean             # T13: AST & O(k) SLP static analysis (346 lines)
│   │   ├── DifferentialTesting.lean        # T14–T15: Generator & unbounded/budgeted verifiers (413 lines)
│   │   ├── Correctness.lean                # T15a–T15d: Total correctness & budget safety (217 lines)
│   │   └── Certificate.lean                # T16: Eq/Neq certificates & independent checkers (335 lines)
│   └── OpenProblems/
│       ├── ProductStructure.lean           # T17: Integral domain & simultaneous product hitting set (241 lines)
│       ├── Cancellation.lean               # T18: Hamming-ball elimination & k=2 proportionality (1,373 lines)
│       └── StructuredHittingSet.lean       # T19a–T19c, T20: Block depth-4 hitting set & equivalence (1,213 lines)
├── tests/
│   └── Tests/
│       ├── Examples.lean                   # Kernel-checked roadmap examples E01–E08 (472 lines)
│       └── Regression.lean                 # Edge cases: n=0, n=1, d=0, SLP, budgets, T12 (340 lines)
├── docs/
│   └── task_delivery_report.md             # Full T01–T20 delivery report & audit log
├── paper/
│   ├── references.bib                      # Bibliography
│   ├── verified_differential_testing.tex   # Full LaTeX research paper
│   └── verified_differential_testing.md    # Markdown edition of the research paper
└── experiments/
    ├── __init__.py                         # Package init (1 line)
    ├── run_benchmarks.py                   # Benchmark harness for Suites A–D (1,022 lines)
    ├── vdt/
    │   ├── __init__.py                     # Public Python API (141 lines)
    │   ├── programs.py                     # AST, SLP, BlockSumOfProducts exact semantics (743 lines)
    │   ├── static_analysis.py              # Sound static analysis for AST/SLP/Block (126 lines)
    │   ├── hitting_set.py                  # P0 sparse & P5 structured generators (504 lines)
    │   ├── verifier.py                     # Unbounded, budgeted, P5 & baseline verifiers (639 lines)
    │   └── certificate.py                  # Independent Eq/BlockEq/Neq checkers (470 lines)
    ├── tests/
    │   ├── conftest.py                     # Pytest path config (10 lines)
    │   └── test_vdt.py                     # 22 unit, E01–E08, P5, and security tests (813 lines)
    └── results/
        ├── benchmark_results.json          # Raw benchmark measurements
        └── summary.md                      # Formatted benchmark summary tables
```

---

## Reproducible Build & Verification Commands

### 1. Build All Lean 4 Proofs and Kernel-Verified Tests

```bash
lake build VerifiedDifferentialTesting Tests
```

Expected output: `Build completed successfully (59 jobs).` with 0 errors and 0 warnings.

### 2. Verify Zero `sorry` / `admit` / `axiom` / `native_decide` and Audit Axioms

Check the top-level theorems' axiom dependencies directly via the Lean 4 kernel:

```bash
lake env lean --stdin <<'EOF'
import VerifiedDifferentialTesting

#print axioms VerifiedDifferentialTesting.main_differential_testing_complete
#print axioms VerifiedDifferentialTesting.main_slp_differential_testing_complete
#print axioms VerifiedDifferentialTesting.main_hittingSet_bounds
#print axioms VerifiedDifferentialTesting.main_end_to_end_verifier
#print axioms VerifiedDifferentialTesting.main_structured_depth4_complete
#print axioms VerifiedDifferentialTesting.HittingSet.totalEncodingBits_le_poly
#print axioms VerifiedDifferentialTesting.HittingSet.hittingSet_totalVerifyCost_le
EOF
```

All theorems report only standard Lean foundational axioms (`[propext, Classical.choice, Quot.sound]`, or `[propext, Quot.sound]` for purely constructive lemmas such as `kroneckerEncode_injective` and `card_prime_divisors_le`).

### 3. Run the Exact-Rational Python Test Suite (22 Tests)

```bash
pytest experiments/tests/test_vdt.py -v
```

Expected output: `22 passed`.

### 4. Reproduce Empirical Benchmarks (Suites A–D)

```bash
python3 experiments/run_benchmarks.py
```

Writes fresh results to `experiments/results/benchmark_results.json` and `experiments/results/summary.md` (exact `fractions.Fraction` arithmetic, fixed seed `20261212`, ~39 s total runtime).

---

## Key Theorem-to-File Index

| Roadmap Item | Theorem Name (Lean 4) | Module |
|---|---|---|
| **T01** (AST/SLP Semantics) | `Semantics.eval_eq_polynomial_eval`, `Semantics.evalRootedSLP_eq_polynomial_eval` | `VerifiedDifferentialTesting/Semantics/PolynomialSemantics.lean` |
| **T02** (PIT Reduction) | `Semantics.equiv_iff_polynomial_sub_eq_zero`, `Semantics.slp_equiv_iff_polynomial_sub_eq_zero` | `VerifiedDifferentialTesting/Semantics/Equivalence.lean` |
| **T03** (Difference Bounds) | `Algebra.program_diff_isBoundedSparse`, `Algebra.slp_diff_isBoundedSparse` | `VerifiedDifferentialTesting/Algebra/Sparsity.lean` |
| **T04** (Kronecker Encoding) | `Algebra.kroneckerEncode_injective`, `Algebra.kroneckerEncode_lt_two_pow` | `VerifiedDifferentialTesting/Algebra/Kronecker.lean` |
| **T05** (Prime Divisor Bound) | `Algebra.card_prime_divisors_le`, `Algebra.card_prime_divisors_lt` | `VerifiedDifferentialTesting/Algebra/PrimeSeparation.lean` |
| **T06** (Prime Separation) | `Algebra.exists_separating_prime`, `Algebra.exists_separating_prime_family`, `Algebra.firstPrimes_le_bound` | `VerifiedDifferentialTesting/Algebra/PrimeSeparation.lean` |
| **T07** (Substitution) | `Algebra.substPoly_ne_zero_of_collision_free`, `Algebra.exists_prime_substPoly_ne_zero` | `VerifiedDifferentialTesting/Algebra/Substitution.lean` |
| **T08** (Vandermonde) | `Algebra.vandermonde_eq_zero_of_distinct`, `Algebra.vandermondeProd_ne_zero` | `VerifiedDifferentialTesting/Algebra/Vandermonde.lean` |
| **T09** (Univariate PIT & Descartes) | `HittingSet.uni_sparse_pit_iff`, `HittingSet.card_pos_roots_lt_sparsity`, `HittingSet.exists_simultaneous_pos_nonroot` | `VerifiedDifferentialTesting/HittingSet/Univariate.lean` |
| **T10 / P0** (Root Theorem) | `main_differential_testing_complete`, `main_slp_differential_testing_complete`, `HittingSet.hittingSet_complete` | `VerifiedDifferentialTesting/HittingSet/Completeness.lean`, `MainTheorem.lean` |
| **T11** (Cardinality Bound) | `HittingSet.hittingSet_length_eq`, `HittingSet.hittingSet_length_le_poly`, `HittingSet.hittingSetDedup_length_le` | `VerifiedDifferentialTesting/HittingSet/UpperBound.lean` |
| **T11B** (Bit-Length & Cost Model) | `HittingSet.pMax_le_poly`, `HittingSet.coordBitLength_le`, `HittingSet.totalEncodingBits_le_poly`, `HittingSet.hittingSet_totalVerifyCost_le` | `VerifiedDifferentialTesting/HittingSet/EncodingComplexity.lean` |
| **T12** (Lower Bound) | `Algebra.exists_nonzero_kernel_vec_list`, `HittingSet.hitting_set_lower_bound`, `main_hittingSet_bounds` | `VerifiedDifferentialTesting/Algebra/LinearNullspace.lean`, `HittingSet/LowerBound.lean`, `MainTheorem.lean` |
| **T13** (Static Analysis) | `Verification.inferBounds_sound`, `Verification.inferBoundsRootedSLP_sound`, `Verification.combinedBounds_sound` | `VerifiedDifferentialTesting/Verification/StaticAnalysis.lean` |
| **T14** (Generator Correctness) | `Verification.generateHittingSet_eq`, `Verification.mem_generateHittingSet_iff` | `VerifiedDifferentialTesting/Verification/DifferentialTesting.lean` |
| **T15** (Verifier Correctness) | `Verification.verifyEquivalence_total`, `Verification.verifyEquivalenceBudgeted_equivalent_sound`, `Verification.verifyEquivalenceSLP_total` | `VerifiedDifferentialTesting/Verification/Correctness.lean` |
| **T16** (Certificate Checkers) | `Verification.checkEq_sound`, `Verification.checkNeq_sound`, `Verification.produceEqCertificate_valid`, `main_end_to_end_verifier` | `VerifiedDifferentialTesting/Verification/Certificate.lean`, `MainTheorem.lean` |
| **T17** (Product Structure) | `OpenProblems.mvPolyProd_eq_zero_iff`, `OpenProblems.prodHittingSet_complete`, `OpenProblems.prodHittingSet_length` | `VerifiedDifferentialTesting/OpenProblems/ProductStructure.lean` |
| **T18** (Cancellation Analysis) | `OpenProblems.sumProdMvPoly_eq_zero_of_hammingBall_all_u`, `OpenProblems.two_product_cancellation_proportional` | `VerifiedDifferentialTesting/OpenProblems/Cancellation.lean` |
| **T19a** (Block Substitution) | `OpenProblems.blockSubst_ne_zero_of_collision_free`, `OpenProblems.exists_prime_blockSubst_ne_zero` | `VerifiedDifferentialTesting/OpenProblems/StructuredHittingSet.lean` |
| **T19b** (Structured Hitting Set) | `OpenProblems.structuredHittingSet_complete` | `VerifiedDifferentialTesting/OpenProblems/StructuredHittingSet.lean` |
| **T19c** (Structured Complexity) | `OpenProblems.structuredHittingSet_length_le`, `OpenProblems.structuredHittingSet_bitWidth_bound` | `VerifiedDifferentialTesting/OpenProblems/StructuredHittingSet.lean` |
| **T20** (Extended Equivalence) | `OpenProblems.block_differential_testing_complete`, `OpenProblems.factorized_differential_testing_complete`, `main_structured_depth4_complete` | `VerifiedDifferentialTesting/OpenProblems/StructuredHittingSet.lean`, `MainTheorem.lean` |

---

## Key Empirical Highlights

All measurements below are taken directly from [`experiments/results/benchmark_results.json`](experiments/results/benchmark_results.json) and [`experiments/results/summary.md`](experiments/results/summary.md) (exact `fractions.Fraction` arithmetic, seed `20261212`, total runtime `38.70 s`). Random differential testing (200 queries) is strictly **refutation-only** and never certifies equivalence.

- **High-Degree Sparse SLPs Beat Full-Grid Testing (`SLP_hd_n4_d16_eq`, $n = 4, d = 16, s = 2$)**:
  - Full grid requires $(16 + 1)^4 = 83,521$ points and times out as `Unknown` at the 20,000-query cap (`1.25 s`).
  - **P0 Sparse** proves `Equivalent` in **364 deduplicated queries** (`484` theoretical points), **53.60 ms**, with an independently verified certificate (`515,108 B`, checked in `15.06 ms`).
  - Scaling analytically to $d = 65,536$ ($n = 4, s = 2$): grid explodes to **$1.84 \times 10^{19}$** points while P0 needs only **$1,636$** theoretical points (`8,407` max coord bits).
- **Structured Depth-4 (P5) Overcomes Exponential Expansion on Factorized Programs (E06, $\prod_{j=1}^m (x_j + 1)$)**:
  - At $m = 6$ ($d = 1$): full grid (`117,649` static-degree points) and P0 (`18,727,040` theoretical points) both return `Unknown` under resource caps; **P5 Structured** proves `Equivalent` in **301 deduplicated queries** (`11,137` theoretical points, max `4` coord bits), **431.32 ms**, certificate `17,637 B` checked in `19.37 ms`.
  - At $m = 10$ ($d = 1$): P0 requires **$1.72 \times 10^{11}$** points while **P5** verifies equivalence live in **821 deduplicated queries** (`50,081` theoretical points, max `5` coord bits) in **1.999 s** (certificate `72,935 B`, checked in `92.67 ms`). At $m = 20$, P0 reaches **$4.61 \times 10^{20}$** points vs. P5's **$392,161$** theoretical points (`6` max coord bits).
  - For multivariate multi-degree blocks (`P5_mv_d8_eq`, two 2-variable blocks, factor degree $8$): **P5** uses **121 queries**, `160.48 ms`, `8,159 B` certificate (`6.78 ms` check, max `21` coord bits), compared to **P0**'s **3,928 queries**, `1.95 s`, `33.91 MB` certificate (`1.25 s` check, max `17,179` coord bits), while full grid (`83,521` points) hits `Unknown`.
- **Diagonal-Vanishing Counterexamples Caught (`P5_k2_diag_vanish_neq`, `P5_k3_diag_vanish_neq`)**:
  - Programs that agree identically on all diagonal points $(u, \ldots, u)$ are refuted by P5's Hamming-ball test points in **2 queries** ($k = 2$, `0.50 ms`) and **7 queries** ($k = 3$, `1.53 ms`), with `113 B` and `127 B` refutation certificates verified in `< 0.03 ms`.
- **Zero False-Equivalence Under Resource Budgets (Suite D, T15d)**:
  - Across all **15** comparative cases and all **14** budget settings (8 `max_queries` caps from `1` to `2000` and 6 `max_coord_bits` caps from `4` to `4096`), the budgeted verifier recorded **0 false `Equivalent` verdicts**; whenever resources are exhausted, it returns `Unknown` (ranging from `86.7%` at `max_queries = 1` down to `26.7%` at `max_queries = 2000`).

---

## Scope, Boundaries & Non-Claims

We explicitly state the mathematical and engineering boundaries of this work:

1. **No Progress Claimed on General PIT (`L0`)**: P0–P4 mechanize known sparse PIT techniques (Klivans–Spielman prime separation + Vandermonde / Ben-Or–Tiwari univariate testing) into a zero-dependency Lean 4 verified differential testing and certificate-checking framework. We make **no claim** of progress on general arithmetic-circuit PIT derandomization (`L0`).
2. **Exact Complexity Boundaries of `T11B` (P3.2)**:
   - Lean 4 formally proves the hitting-set cardinality bound, elementary Chebyshev prime bound $p_{\max} \le 8 K (\operatorname{bitWidth}(K) + 1)$, coordinate and total encoding bit-length bounds polynomial in $(n, s, \operatorname{bitWidth}(d))$, and the abstract `CostModel` decomposition inequality.
   - Concrete Turing-machine/RAM step-count complexity of hitting-set generation is **not** mechanized as a step-count model in Lean.
   - Exact rational evaluation of compact SLPs with repeated squaring (e.g., $x^{2^k}$ in $k+1$ instructions) can still incur **exponential intermediate bit-growth** $\Omega(2^k)$; accordingly, we do **not** claim unconditional polynomial bit-time verification for unrestricted repeated-squaring DAGs.
3. **Exact Semantic Model ($\mathbb{Q}$ vs. Machine Arithmetic)**: All completeness proofs hold for loop-free, branch-free, division-free arithmetic programs under **exact rational semantics** ($\mathbb{Q}$). They do **not** directly apply to IEEE-754 floating-point arithmetic, fixed-width modular machine integers, or Turing-complete languages with control flow.
4. **Exact Scope of P5 (`T17`–`T20`)**:
   - P5 applies strictly to depth-4 sum-of-products circuits over **known, pairwise disjoint variable blocks** over ordered characteristic-0 fields ($\mathbb{Q}$).
   - Hitting-set size is polynomial in $(m, b, s, \log(d+1))$ for **constant top fan-in $k = O(1)$**, and exponential $(m k s)^{O(k)}$ in $k$. It does **not** cover unknown variable partitions, overlapping variables across blocks, or finite fields.
   - P5 equivalence theorems (`block_differential_testing_complete`, `factorized_differential_testing_complete`, `main_structured_depth4_complete`) are mechanically verified in Lean 4, whereas the P5 executable certificate checker (`check_block_eq_certificate`) is implemented and regression-tested in the Python reference artifact (while P4's independent checkers `checkEq` / `checkNeq` are fully mechanized in Lean 4).
5. **Random Differential Testing**: Random sampling is included in benchmarks solely as a refutation baseline; passing random queries (`NoCounterexampleFound`) is sound for refutation only and **never** constitutes an equivalence proof.
