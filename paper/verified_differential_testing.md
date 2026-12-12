# Provably Complete Differential Testing via Polynomial Identity Testing: A Zero-Dependency Lean 4 Formalization and Extension to Variable-Partitioned Depth-4 Circuits

**Verified Differential Testing Project**

---

## Abstract

Differential testing compares two programs by executing them on concrete inputs and reporting any discrepancy as a counterexample. While universally sound for refutation, testing on arbitrary or randomized inputs is fundamentally incomplete: passing finitely many tests never proves semantic equivalence. For loop-free, branch-free arithmetic programs and straight-line programs (SLPs) over exact rationals $\mathbb{Q}^n$, however, semantic equivalence reduces bijectively to Polynomial Identity Testing (PIT).

We present a complete, zero-dependency Lean 4.36.0 formalization (28 files, 13,575 lines of code, 884 machine-checked theorems, zero `sorry`s, zero custom axioms, and no Mathlib dependency) that turns deterministic sparse PIT into an end-to-end verified differential testing framework, together with an extension to variable-partitioned depth-4 ($\Sigma\Pi\Sigma\Pi$) arithmetic programs. First, we mechanize the full sparse-PIT pipeline (Tasks T01–T16): exact AST and DAG/SLP polynomial semantics, equivalence-to-PIT reduction, base-$(d+1)$ Kronecker encoding, elementary prime-divisor and Chebyshev prime bounds ($p \le 8K(\operatorname{bitWidth}(K)+1)$ via central binomial coefficients and Legendre's formula), Klivans–Spielman modular weight substitution, Vandermonde invertibility, the Root Completeness Theorem for universal hitting sets $H_{n,d,s}$ of size at most $4s^3 n\lceil\log_2(d+1)\rceil + 2s$, explicit coordinate and total bit-length bounds, an abstract verification cost decomposition, a Gaussian-elimination universal lower bound $|H| \ge \min(2s, (d+1)^n)$, sound $O(k)$ DAG static analysis, an executable hitting-set generator, unbounded and resource-budgeted verifiers, and independent machine-checkable certificate checkers (`checkEq`/`checkNeq`).

Second, to overcome the exponential $2^m$ static sparsity blowup of factorized programs such as $\prod_{j=1}^m (x_j + 1)$, we formalize a black-box hitting set for variable-partitioned depth-4 programs $\sum_{i=1}^k \prod_{j=1}^m f_{ij}(x^{(j)})$ with **known, pairwise disjoint** variable blocks over $\mathbb{Q}$ (Tasks T17–T20). Combining a purely algebraic, calculus-free Lean 4 proof of Descartes' Rule of Signs over $\mathbb{Q}$, simultaneous family prime separation, and inductive row elimination over Hamming balls of radius $k-1$, we obtain a deterministic hitting set of size $\operatorname{poly}(m,b,s,\log(d+1))\cdot(mks)^{O(k)}$ and coordinate bit-length $\operatorname{poly}(m,b,k,s,\log(d+1))$—avoiding the $s^m$ expansion blowup while depending only logarithmically on $d$.

Third, we validate the framework with a cross-verified exact-rational Python reference implementation (4,469 LOC, 22 unit tests) and four empirical benchmark suites. On high-degree sparse SLPs ($n=4, s=2, d=65{,}536$), the sparse hitting set requires $1{,}636$ points versus $1.84 \times 10^{19}$ for a full grid; on factorized programs $\prod_{j=1}^m (x_j+1)$ at $m=20$, the structured hitting set reduces theoretical test cardinality from $4.61 \times 10^{20}$ (sparse PIT) to $392{,}161$ points; across all budget sweeps, the budgeted verifier achieves zero false `Equivalent` verdicts. Throughout, we maintain strict scientific boundaries: our sparse-PIT core mechanizes known algebraic techniques rather than advancing general PIT, our bit-length theorems do not claim unconditional polynomial bit-time under repeated squaring, and our depth-4 extension applies specifically to known disjoint blocks over ordered characteristic-$0$ fields.

---

## 1. Introduction and Research Boundaries

Differential testing [McKeeman1998] is one of the most practical techniques in software verification and compiler validation: given two candidate implementations $P$ and $Q$, one executes both on a suite of concrete inputs $x$ and checks whether $\operatorname{eval}(P,x) = \operatorname{eval}(Q,x)$. If a discrepancy is observed, the input $x$ serves as an immediately checkable refutation witness proving $P \not\equiv Q$. Yet differential testing suffers from a classical asymmetry: **random or heuristic testing is sound for refutation only and can never establish semantic equivalence**. Even when $P$ and $Q$ compute polynomials over $\mathbb{Q}^n$ and agree on hundreds of random rational points, the Schwartz–Zippel–DeMillo–Lipton lemma [DeMilloLipton1978, Zippel1979, Schwartz1980] yields only a probabilistic error bound, never a deductive proof of equivalence.

When programs are restricted to finite, loop-free, branch-free arithmetic circuits or straight-line programs (SLPs) computing over exact rationals $\mathbb{Q}$, semantic equivalence coincides exactly with **Polynomial Identity Testing (PIT)**: $P \equiv Q$ if and only if the formal difference polynomial $D_{P,Q} = f_P - f_Q \in \mathbb{Q}[x_1,\dots,x_n]$ is identically zero. A **black-box deterministic hitting set** $H \subseteq \mathbb{Q}^n$ for a program class $\mathcal{C}$ transforms differential testing from a heuristic bug-finder into a **provably complete** decision procedure: testing $P$ and $Q$ on every $x \in H$ is mathematically equivalent to quantifying over the infinite rational space $\mathbb{Q}^n$.

### 1.1 Research Hierarchy and Explicit Non-Claims

Derandomizing PIT for *general* arithmetic circuits is one of the central open problems in theoretical computer science: by the landmark theorem of Kabanets and Impagliazzo [KabanetsImpagliazzo2004], deterministic polynomial-time PIT for general arithmetic circuits implies super-polynomial circuit lower bounds (either $\mathrm{NEXP} \not\subseteq \mathrm{P/poly}$ or the Permanent has no polynomial-size arithmetic circuits). Furthermore, the depth-reduction theorems of Agrawal–Vinay [AgrawalVinay2008], Koiran [Koiran2012], and Tavenas [Tavenas2015] show that even general depth-4 ($\Sigma\Pi\Sigma\Pi$) circuits capture the difficulty of general PIT. Comprehensive surveys of arithmetic circuits and PIT are given by Saxena [Saxena2009] and Shpilka and Yehudayoff [ShpilkaYehudayoff2010].

To avoid overstatement, we organize our work around a four-level research hierarchy:

| Level | Scope | What This Paper Delivers | Explicit Non-Claim / Boundary |
|---|---|---|---|
| **L0** | General PIT | None (context only) | No progress on general PIT [KabanetsImpagliazzo2004]. |
| **L1** | Depth-4 $\Sigma\Pi\Sigma\Pi$ (P5 / T17–T20) | Mechanized black-box hitting set for *known disjoint* blocks over $\mathbb{Q}$; size $\operatorname{poly}(m,b,s,\log(d+1))\cdot(mks)^{O(k)}$ | Exponential in $k$; does *not* handle unknown partitions, overlapping variables, or finite fields. |
| **L2** | Sparse AST/SLP PIT (P0–P4 / T01–T16) | Zero-dependency Lean 4 completeness, complexity/lower-bound proofs, verified verifiers & `checkEq`/`checkNeq` | Mechanizes known sparse PIT [KlivansSpielman2001, BenOrTiwari1988]; no concrete Turing/RAM step-count theorem; repeated squaring can cause exponential intermediate bit-growth. |
| **L3** | Foundational primitives | Self-contained Lean 4.36.0 algebra, prime bounds, linear nullspace, Descartes' rule | Exact $\mathbb{Q}$ semantics only (not IEEE-754 floats or fixed-width machine integers). |

We emphasize four additional scientific boundaries up front:

1. **Exact rational arithmetic vs. machine arithmetic:** Our semantic equivalence theorems hold for exact $\mathbb{Q}$ arithmetic without rounding or overflow. Translating them to IEEE-754 floating-point or fixed-width two's-complement integers would require separate semantic soundness proofs.
2. **Bit-length vs. step-count and intermediate evaluation cost (T11B):** Lean formally proves cardinality bounds, the elementary Chebyshev prime bound $p \le 8K(\operatorname{bitWidth}(K)+1)$, coordinate bit-length $\le 1 + (2s-1)(p_{\max}-1)$, total hitting-set encoding bit-length, and an abstract additive `CostModel` decomposition. We do *not* mechanize a concrete Turing/RAM step-count model for generator runtime, and we explicitly note that exact rational evaluation of an arbitrary SLP can still incur *exponential* intermediate bit-growth under repeated squaring (e.g., computing $x^{2^k}$ in $k$ multiplications).
3. **Lean vs. Python certificate checkers for P4 vs. P5:** For sparse programs (P4 / T16), both equivalence (`checkEq`) and non-equivalence (`checkNeq`) independent certificate checkers and their soundness theorems (`checkEq_sound`, `checkNeq_sound`) are mechanized in Lean 4. For variable-partitioned depth-4 programs (P5 / T20), the equivalence theorems (`block_differential_testing_complete`, `factorized_differential_testing_complete`) are mechanized in Lean 4, whereas the executable structured certificate checker (`check_block_eq_certificate`) is implemented and unit-tested in the Python reference artifact.
4. **Random testing is refutation-only:** In all experiments, random differential testing reports `NoCounterexampleFound (Incomplete)` when no discrepancy is found and *never* certifies `Equivalent`.

### 1.2 Summary of Contributions

1. **Zero-Dependency Lean 4.36.0 Formalization of Sparse Differential Testing (Sections 2–5):** Starting solely from Lean 4's `Init` and `Std` libraries (no Mathlib), we construct a 13,575-LOC verified framework covering every task T01–T16: AST and DAG/SLP semantics, PIT reduction, Kronecker encoding, prime separation, Chebyshev prime bounds, Vandermonde invertibility, Root Theorem P0, encoding bit-length bounds, universal Gaussian-elimination lower bounds, $O(k)$ DAG static analysis, verified computable hitting-set generation, total and budgeted verifiers, and independent certificate checkers.
2. **Structured Depth-4 PIT for Variable-Partitioned Programs (Section 6):** Motivated by the exponential $2^m$ static sparsity blowup of factorized programs such as $\prod_{j=1}^m (x_j+1)$, we formalize a purely algebraic proof of Descartes' Rule of Signs over $\mathbb{Q}$, simultaneous product hitting sets (T17), a $k=2$ factor-proportionality theorem and general inductive Hamming-ball row-elimination theorem (T18), structure-preserving simultaneous block substitution (T19a), a structured hitting set (T19b) with explicit cardinality and logarithmic-in-$d$ coordinate bit-length bounds (T19c), and extended differential testing equivalence theorems (T20), together with a comparative positioning table against the PIT and formalization literature.
3. **Cross-Verified Reference Artifact and Empirical Evaluation (Sections 7–8):** We complement the Lean kernel proofs with a 4,469-LOC exact-rational (`fractions.Fraction`) Python implementation and four benchmark suites empirically quantifying query counts, coordinate bit-lengths, runtime, certificate size and verification speedup, and budget-sweep safety (zero false `Equivalent` results across all configurations).

---

## 2. Program Model, Polynomial Semantics, and PIT Reduction (P1 / T01–T03)

### 2.1 Program Syntax: ASTs and Shared-Register Straight-Line Programs

We formalize two syntactic representations of loop-free, branch-free arithmetic programs over $n$ rational inputs in `VerifiedDifferentialTesting/Semantics/Syntax.lean`:

- **Expression trees (`Program n`):** An inductive AST with five constructors: rational constants (`const c` for $c \in \mathbb{Q}$), input variables (`var i` for $i \in \mathrm{Fin}\;n$), addition (`add`), subtraction (`sub`), and multiplication (`mul`).
- **Straight-line programs (`SLP n k`, `RootedSLP n`):** An acyclic DAG of $k$ instructions where instruction $j$ (`SLPInstr n j`) can reference only strictly earlier registers $a, b \in \mathrm{Fin}\;j$. A `RootedSLP n` pairs a length `len`, a body `SLP n len`, and a designated output register `output : Fin len`.

Exact operational evaluation (`eval` for `Program n`, `evalSLP` and `evalRootedSLP` for DAGs) is defined in `Semantics/Evaluation.lean`. `RootedSLP` supports shared subexpressions and repeated squaring in linear instruction count without syntactic unfolding, while `evalRootedSLP_eq_eval_toProgram` proves exact semantic agreement with the unfolded AST `S.toProgram`.

### 2.2 Canonical Sparse Polynomials and Semantic Agreement (T01)

Because the formalization is zero-dependency, `Algebra/PolyCore.lean` (2,622 LOC) builds canonical sparse polynomial rings from scratch:

- `Monomial n` stores an exponent list of length $n$ with a strict lexicographic total order `Monomial.lt` compatible with componentwise addition.
- `SparseAssoc` implements strictly sorted, nonzero-coefficient association lists over any ordered additive key type, providing unique canonical normal forms with extensional equality by coefficients (`MvPoly.ext`, `UniPoly.ext`), ring operations, exact sparsity (`sparsity := terms.length`), support (`support`), individual-variable degree bounds (`degBounded d`), and integral-domain zero-divisor freedom (`MvPoly.mul_eq_zero`, `UniPoly.mul_eq_zero`).

Both `Program n` and `RootedSLP n` compile to canonical sparse multivariate polynomials via `toMvPoly` and `toMvPolyRootedSLP` (`Semantics/PolynomialSemantics.lean`).

> **Theorem 2.1 (T01: AST and SLP Polynomial Semantics).**
> For every arithmetic program `P : Program n`, rooted straight-line program `S : RootedSLP n`, and rational input $x : \mathrm{Fin}\;n \to \mathbb{Q}$:
> $$\operatorname{eval}(P, x) = (\texttt{toMvPoly}\;P).\operatorname{eval}(x) \qquad\text{and}\qquad \texttt{evalRootedSLP}(S, x) = (\texttt{toMvPolyRootedSLP}\;S).\operatorname{eval}(x).$$
> *Lean identifiers:* `eval_eq_polynomial_eval`, `toMvPolyRootedSLP_eq`, `evalRootedSLP_eq_polynomial_eval`.

### 2.3 Equivalence-to-PIT Reduction and Difference Closure (T02–T03)

Semantic equivalence is defined pointwise over all rational assignments:
$$\texttt{ProgramEquivalent}\;P\;Q :\Longleftrightarrow \forall x \in \mathbb{Q}^n,\; \operatorname{eval}(P, x) = \operatorname{eval}(Q, x),$$
and analogously `SLPEquivalent` for `RootedSLP n`. Over a finite field, a nonzero formal polynomial (e.g., $x^q - x$ over $\mathbb{F}_q$) can induce the zero function; over the infinite field $\mathbb{Q}$, pointwise vanishing implies formal identity. We prove `mvPoly_eq_zero_of_eval_eq_zero_all` in `Semantics/Equivalence.lean` by induction on $n$: for $n+1$ variables, fixing any tail vector $y \in \mathbb{Q}^n$ yields a univariate polynomial `partialEvalTail f y` in $x_0$ that vanishes on all of $\mathbb{Q}$, hence is identically zero (`UniPoly.eq_zero_of_eval_eq_zero_all`); therefore every coefficient slice `sliceHead f e` vanishes on all of $\mathbb{Q}^n$ and is identically zero by the induction hypothesis.

> **Theorem 2.2 (T02: Bidirectional PIT Reduction).**
> For all `P, Q : Program n` and `S₁, S₂ : RootedSLP n`:
> $$\texttt{ProgramEquivalent}\;P\;Q \iff \texttt{toMvPoly}\;P - \texttt{toMvPoly}\;Q = 0,$$
> $$\texttt{SLPEquivalent}\;S_1\;S_2 \iff \texttt{toMvPolyRootedSLP}\;S_1 - \texttt{toMvPolyRootedSLP}\;S_2 = 0.$$
> *Lean identifiers:* `equiv_iff_polynomial_eq`, `equiv_iff_polynomial_sub_eq_zero`, `slp_equiv_iff_polynomial_sub_eq_zero`.

We define the bounded-sparse program class $\mathcal{C}_{n,d,s}$ via `MvPoly.IsBoundedSparse f d s`, meaning every monomial $m \in \operatorname{supp}(f)$ satisfies $m_i \le d$ for all $i \in \mathrm{Fin}\;n$ and $\operatorname{sparsity}(f) \le s$ (lifted to programs as `Algebra.IsBoundedSparse` and `Algebra.IsBoundedSparseSLP` in `Algebra/Sparsity.lean`). Using support-based degree bounds handles the zero polynomial cleanly (`IsBoundedSparse_zero`).

> **Theorem 2.3 (T03: Bounded-Sparsity Closure of Difference Polynomials).**
> If $P, Q \in \mathcal{C}_{n,d,s}$ (resp. $S_1, S_2$ are $(d,s)$-bounded-sparse SLPs), then $D_{P,Q} = \texttt{toMvPoly}\;P - \texttt{toMvPoly}\;Q$ (resp. $\texttt{toMvPolyRootedSLP}\;S_1 - \texttt{toMvPolyRootedSLP}\;S_2$) is $(d, 2s)$-bounded-sparse: every variable exponent in its support is at most $d$ and its sparsity is at most $2s$.
> *Lean identifiers:* `diff_isBoundedSparse`, `program_diff_isBoundedSparse`, `slp_diff_isBoundedSparse`.

---

## 3. Deterministic Hitting Set Construction and Completeness (P2 & P0 / T04–T10)

By Theorems 2.1–2.3, proving equivalence of $P, Q \in \mathcal{C}_{n,d,s}$ reduces to testing whether a $(d, 2s)$-bounded-sparse polynomial $D \in \mathbb{Q}[x_1,\dots,x_n]$ is identically zero. Following the prime-compressed Kronecker paradigm of Klivans and Spielman [KlivansSpielman2001] combined with Vandermonde univariate testing [BenOrTiwari1988], we construct a universal, black-box hitting set $H_{n,d,s}$ depending solely on $(n,d,s)$.

### 3.1 Kronecker Monomial Encoding and Exact Bit-Width (T04)

In `Algebra/Kronecker.lean`, for base $B = d + 1$ and exponent vector $a : \mathrm{Fin}\;n \to \mathbb{N}$, we define
$$E_{n,d}(a) = \sum_{i=0}^{n-1} a_i (d+1)^i \qquad (\texttt{kroneckerEncode}\;n\;d\;a),$$
together with the exact binary width $\operatorname{bitWidth}(d) = \lceil\log_2(d+1)\rceil$ (`bitWidth 0 = 0`, `bitWidth (d+1) = 1 + bitWidth ((d+1)/2)`), proved tight via $d + 1 \le 2^{\operatorname{bitWidth}(d)}$ (`succ_le_two_pow_bitWidth`) and $2^{\operatorname{bitWidth}(d)-1} < d+1$ for $d \ge 1$ (`two_pow_bitWidth_sub_one_lt`).

> **Theorem 3.1 (T04: Kronecker Injectivity and Binary Range Bound).**
> For all $n, d \in \mathbb{N}$ (including $d = 0$ and $n = 0$) and all $a, b : \mathrm{Fin}\;n \to \mathbb{N}$ with $a_i, b_i \le d$:
> 1. $E_{n,d}(a) < (d+1)^n \le 2^{n \cdot \operatorname{bitWidth}(d)}$ (`kroneckerEncode_lt`, `kroneckerEncode_lt_two_pow`);
> 2. $E_{n,d}(a) = E_{n,d}(b) \iff a = b$ (`kroneckerEncode_injective`, `kroneckerEncode_eq_iff`);
> 3. $E_{n,d}(a) \bmod p = \bigl(\sum_{i=0}^{n-1} a_i ((d+1)^i \bmod p)\bigr) \bmod p$ (`kroneckerEncode_mod_eq`).

### 3.2 Prime Divisor Bound, Chebyshev Bound, and Universal Prime Separation (T05–T06)

In `Algebra/PrimeSeparation.lean` (1,528 LOC), we define `IsPrime`, a verified $O(\sqrt{p})$ computable primality checker `isPrimeBool` (`isPrimeBool_iff`), Euclid's lemma (`IsPrime.dvd_mul`), Euclid's theorem on infinitely many primes (`exists_infinite_primes`), and a computable prime-list generator `firstPrimes K` returning the first $K$ primes in strictly increasing order (`firstPrimes_length`, `firstPrimes_sorted`, `firstPrimes_all_prime`, `firstPrimes_complete`).

> **Theorem 3.2 (T05: Distinct Prime Divisor Bound and Elementary Chebyshev Prime Bound).**
> 1. If $1 \le M \le 2^k$ and $ps$ is a duplicate-free list of primes all dividing $M$, then $|ps| \le k$ (`card_prime_divisors_le`, via $2^{|ps|} \le \prod_{p \in ps} p \mid M$).
> 2. For every $K \in \mathbb{N}$ and every $p \in \texttt{firstPrimes}\;K$,
>    $$p \le 8K(\operatorname{bitWidth}(K) + 1) \qquad (\texttt{firstPrimes\_le\_bound}).$$

*Proof sketch of the Chebyshev bound.* Without invoking analytic number theory or the Prime Number Theorem, we prove in pure elementary arithmetic that central binomial coefficients satisfy $2^m \le \binom{2m}{m}$ (`two_pow_le_centralBinom`), formalize $p$-adic valuations (`padicVal`) and Legendre's formula $v_p(m!) = \sum_{j \ge 1} \lfloor m/p^j\rfloor$ (`padicVal_factorial`), deduce $p^{v_p(\binom{2m}{m})} \le 2m$ (`prime_pow_padicVal_centralBinom_le`), and bound $\binom{2m}{m} \le (2m)^{\pi(2m)}$. For $K \ge 1$, setting $m = 4K(\operatorname{bitWidth}(K)+1)$ yields $(2m)^{K-1} < 2^m \le \binom{2m}{m}$, forcing at least $K$ primes below $2m = 8K(\operatorname{bitWidth}(K)+1)$ (the case $K=0$ is vacuous).

Applying Theorem 3.2(1) to the product $M$ of nonzero pairwise Kronecker distances $|E_{n,d}(a) - E_{n,d}(b)| < 2^{L(n,d)}$ where $L(n,d) = n \cdot \operatorname{bitWidth}(d)$ yields universal prime separation—both for a single support list and simultaneously for an entire family of $m$ lists (which powers Section 6):

> **Theorem 3.3 (T06: Universal Prime Separation and Simultaneous Family Generalization).**
> Let $L(n,d) = n \cdot \operatorname{bitWidth}(d)$, $\texttt{primeCount}(n,d,r) = \binom{r}{2}L(n,d) + 1$, and $\texttt{familyPrimeCount}(m,n,d,r) = m\binom{r}{2}L(n,d) + 1$.
> 1. For any list $A$ of at most $r$ exponent vectors in $\{0,\dots,d\}^n$, there exists $p \in \texttt{firstPrimes}(\texttt{primeCount}(n,d,r))$ such that $E_{n,d}(a) \bmod p \neq E_{n,d}(b) \bmod p$ for all distinct $a,b \in A$ (`exists_separating_prime`).
> 2. For any family $\mathcal{A} = (A_1,\dots,A_\ell)$ with $\ell \le m$ lists, each of length $\le r$ in $\{0,\dots,d\}^n$, there exists a *single* prime $p \in \texttt{firstPrimes}(\texttt{familyPrimeCount}(m,n,d,r))$ simultaneously separating all distinct pairs within every $A_j \in \mathcal{A}$ (`exists_separating_prime_family`).

### 3.3 Modular Weight Substitution and Vandermonde Univariate PIT (T07–T09)

For prime $p$ and variable $i \in \mathrm{Fin}\;n$, define the modular Kronecker weight $w_i(d,p) = (d+1)^i \bmod p$ (`Algebra.weight`), substituted monomial exponent $\texttt{substExp}(d,p,m) = \sum_{i=0}^{n-1} m_i w_i(d,p)$, curve point $\texttt{substPoint}(n,d,p,t)_i = t^{w_i(d,p)}$, and substituted univariate polynomial $g_p(t) = \texttt{substPoly}(d,p,D) \in \mathbb{Q}[t]$ (`Algebra/Substitution.lean`).

> **Theorem 3.4 (T07: Non-Zero Preserving Modular Substitution).**
> For any `D : MvPoly n`, prime $p$, and $t \in \mathbb{Q}$:
> 1. $(\texttt{substPoly}\;d\;p\;D).\operatorname{eval}(t) = D.\operatorname{eval}(\texttt{substPoint}\;n\;d\;p\;t)$ (`eval_substPoly`);
> 2. $(\texttt{substPoly}\;d\;p\;D).\operatorname{sparsity} \le D.\operatorname{sparsity}$ (`substPoly_sparsity_le`), and if `D.degBounded d` and $p \ge 1$, then $(\texttt{substPoly}\;d\;p\;D).\texttt{natDegree} \le nd(p-1)$ (`substPoly_natDegree_le`);
> 3. If $D \neq 0$, `D.degBounded d`, and $D.\operatorname{sparsity} \le r$, there exists $p \in \texttt{firstPrimes}(\texttt{primeCount}(n,d,r))$ such that $\texttt{substPoly}\;d\;p\;D \neq 0$ (`exists_prime_substPoly_ne_zero`).

To test whether a univariate polynomial $g(t) = \sum_{i=1}^r c_i t^{e_i}$ with $r \le m$ distinct exponents is identically zero, we evaluate $g$ at the dyadic geometric progression $T_m = \{2^0, 2^1, \dots, 2^{m-1}\}$ (`uniTestPoints m`). If $g(2^j) = 0$ for all $0 \le j < r$, then $c$ lies in the kernel of the $r \times r$ Vandermonde matrix $V_{j,i} = (2^{e_i})^j$. In `Algebra/Vandermonde.lean`, we prove both kernel triviality by elementary induction on $r$ (`vandermonde_eq_zero_of_distinct`) and explicit non-vanishing of the Vandermonde determinant product $\prod_{0 \le i < k < r}(z_k - z_i) \neq 0$ (`vandermondeProd_ne_zero`, `vandermondeProd_two_pow_ne_zero`). Combining this with canonical `UniPoly` structure in `HittingSet/Univariate.lean` yields:

> **Theorem 3.5 (T08–T09: Univariate Sparse PIT Completeness).**
> For every univariate polynomial `g : UniPoly` with $g.\operatorname{sparsity} \le m$,
> $$g = 0 \iff \forall t \in \texttt{uniTestPoints}\;m,\; g.\operatorname{eval}(t) = 0.$$
> *Lean identifiers:* `uni_sparse_pit_complete`, `uni_sparse_pit_iff`, `exists_uni_witness`.

### 3.4 Universal Hitting Set and Root Theorem P0 (T10)

In `HittingSet/Multivariate.lean`, we define the universal black-box hitting set
$$H_{n,d,s} = \texttt{hittingSet}\;n\;d\;s = \bigl[\,\texttt{testPoint}\;n\;d\;p\;j \;\big|\; p \in \texttt{firstPrimes}(K_{n,d,2s}),\; 0 \le j < 2s\,\bigr],$$
where $K_{n,d,2s} = \texttt{primeCount}(n,d,2s) = \binom{2s}{2} n\,\operatorname{bitWidth}(d) + 1$ and $(\texttt{testPoint}\;n\;d\;p\;j)_i = 2^{j \cdot w_i(d,p)}$. Combining Theorems 2.1–3.5 in `HittingSet/Completeness.lean` and exporting in `MainTheorem.lean` yields Root Theorem P0:

> **Theorem 3.6 (P0 / T10: Provably Complete Differential Testing for Sparse Programs and SLPs).**
> For all $n, d, s \in \mathbb{N}$:
> 1. **Polynomial completeness (`hittingSet_complete`):** For any $(d, 2s)$-bounded-sparse `D : MvPoly n`,
>    $$D = 0 \iff \forall x \in H_{n,d,s},\; D.\operatorname{eval}(x) = 0.$$
> 2. **AST program completeness (`differential_testing_complete`, `main_differential_testing_complete`):** For any $P, Q \in \mathcal{C}_{n,d,s}$,
>    $$\texttt{ProgramEquivalent}\;P\;Q \iff \forall x \in H_{n,d,s},\; \operatorname{eval}(P,x) = \operatorname{eval}(Q,x).$$
> 3. **DAG / SLP completeness (`slp_differential_testing_complete`, `main_slp_differential_testing_complete`):** For any $(d,s)$-bounded-sparse `S₁, S₂ : RootedSLP n`,
>    $$\texttt{SLPEquivalent}\;S_1\;S_2 \iff \forall x \in H_{n,d,s},\; \texttt{evalRootedSLP}(S_1,x) = \texttt{evalRootedSLP}(S_2,x).$$

---

## 4. Complexity Upper Bounds, Bit-Length, and Universal Lower Bound (P3 / T11, T11B, T12)

### 4.1 Hitting-Set Cardinality Bounds (T11)

In `HittingSet/UpperBound.lean`, we prove exact and closed-form cardinality bounds for $H_{n,d,s}$ and its computably deduplicated variant `hittingSetDedup n d s`:

> **Theorem 4.1 (T11: Exact and Polynomial Cardinality Bounds).**
> For all $n, d, s \in \mathbb{N}$:
> $$|H_{n,d,s}| = 2s \left(\binom{2s}{2} n\,\operatorname{bitWidth}(d) + 1\right) \le 4 s^3 n\,\operatorname{bitWidth}(d) + 2s,$$
> $$|H_{n,0,s}| = 2s, \qquad |\texttt{hittingSetDedup}\;n\;d\;s| \le |H_{n,d,s}|.$$
> *Lean identifiers:* `hittingSet_length_eq`, `hittingSet_length_le_poly`, `hittingSet_length_deg_zero`, `hittingSetDedup_length_le`.

Compared to the Cartesian interpolation grid $\{0,\dots,d\}^n$ of size $(d+1)^n$, $|H_{n,d,s}| = O(s^3 n \log(d+1) + s)$ replaces exponential dependence on $n$ and polynomial dependence on $d$ with linear dependence on $n$ and logarithmic dependence on $d+1$, at the cost of cubic dependence on sparsity $s$.

### 4.2 Input Encoding Bit-Length and Abstract Verification Cost (T11B)

In `HittingSet/EncodingComplexity.lean`, every coordinate of `testPoint n d p j` is identified with the exact positive integer power of two $\texttt{coordVal}(d,p,j,i) = 2^{j \cdot w_i(d,p)}$ (`testPoint_eq_natCast`), whose binary bit-length is $\texttt{natBitLength}(2^e) = e + 1$ (`natBitLength_two_pow`). Letting $p_{\max} = \texttt{pMax}\;n\;d\;s$ denote the largest prime in `firstPrimes K` with $K = \texttt{primeCount}(n,d,2s)$:

> **Theorem 4.2 (T11B: Coordinate Bit-Length, Total Encoding Bit-Length, and Cost Decomposition).**
> For all $n, d, s \in \mathbb{N}$:
> 1. **Maximum prime (`pMax_le_poly`):** $p_{\max} \le 8 K (\operatorname{bitWidth}(K) + 1)$.
> 2. **Per-coordinate bit-length (`coordBitLength_le`):** For every $p \in \texttt{firstPrimes}(K)$, $j < 2s$, and $i \in \mathrm{Fin}\;n$,
>    $$\texttt{natBitLength}(\texttt{coordVal}\;d\;p\;j\;i) \le 1 + (2s - 1)(p_{\max} - 1) = \widetilde{O}(s^3 n \log(d+1) + s).$$
> 3. **Total encoding bit-length (`totalEncodingBits_le`, `totalEncodingBits_le_closed_form`, `totalEncodingBits_le_poly`):**
>    $$\texttt{totalEncodingBits}(n,d,s) \le |H_{n,d,s}| \cdot n \cdot \bigl(1 + (2s-1)(p_{\max}-1)\bigr) = \operatorname{poly}(n, s, \operatorname{bitWidth}(d)).$$
> 4. **Abstract cost decomposition (`CostModel`, `hittingSet_totalVerifyCost_le`):** Given analysis cost $t_{\mathrm{Analysis}}$, generation cost $t_{\mathrm{Gen}}$, and per-point evaluation/comparison bounds $B_P, B_Q, B_C$ on $H_{n,d,s}$,
>    $$\texttt{totalVerifyCost}\;M\;H_{n,d,s} \le t_{\mathrm{Analysis}} + t_{\mathrm{Gen}} + (4s^3 n\,\operatorname{bitWidth}(d) + 2s)(B_P + B_Q + B_C).$$

**Remark 4.3 (Complexity Boundary of T11B).** We highlight two strict boundaries for Theorem 4.2:
- *What is vs. is not mechanized:* Lean formally verifies the cardinality, elementary Chebyshev prime bound, per-coordinate and total binary encoding bit-length bounds, and the abstract `CostModel` summation inequality. A concrete Turing-machine or RAM step-count theorem for the prime-generation and point-generation algorithms is *not* mechanized in Lean 4 (standard sieving runs in $\operatorname{poly}(K)$ time on a RAM).
- *Intermediate bit-growth during exact evaluation:* Even though every input coordinate of $H_{n,d,s}$ has bit-length $\operatorname{poly}(n,s,\log(d+1))$, evaluating an arithmetic SLP of size $k$ in exact rational arithmetic can produce intermediate values of bit-length $\Omega(2^k)$ under repeated squaring (e.g., $x^{2^k}$ computed in $k$ multiplications). Hence $B_P$ and $B_Q$ are kept explicit in `CostModel` rather than claiming unconditional polynomial exact-evaluation bit-time for arbitrary compact DAGs.

### 4.3 Universal Non-Adaptive Lower Bound (T12)

To assess the tightness of $|H_{n,d,s}|$, we prove an information-theoretic lower bound for *any* fixed, non-adaptive black-box hitting set complete for $\mathcal{C}_{n,d,s}$. In `Algebra/LinearNullspace.lean`, we mechanize exact rational Gaussian elimination by induction on the number of rows: every $m \times q$ rational matrix with $m < q$ admits a nonzero kernel vector (`exists_nonzero_kernel_vec`, `exists_nonzero_kernel_vec_list`). In `HittingSet/LowerBound.lean`, we enumerate all $(d+1)^n$ distinct monomials of individual degree $\le d$ (`allBoundedMonomials`), select the first $q = \min(2s, (d+1)^n)$, construct a nonzero kernel polynomial $D$ vanishing on $H$ whenever $|H| < q$ (`exists_vanishing_nonzero_poly`), split $D$'s terms into two halves of size at most $s$ so $D = f_1 - f_2$, and synthesize explicit AST programs `P = programOfMvPoly f₁` and `Q = programOfMvPoly f₂` (`exists_indistinguishable_pair_of_lt`).

> **Theorem 4.4 (T12: Universal Lower Bound for Fixed Non-Adaptive Hitting Sets).**
> Let `H : List (Fin n → Rat)` be any fixed finite test set such that for all $P, Q \in \mathcal{C}_{n,d,s}$, agreement of $P$ and $Q$ on $H$ implies `ProgramEquivalent P Q`. Then
> $$\min\!\bigl(2s,\; (d+1)^n\bigr) \le |H|.$$
> *Lean identifiers:* `hitting_set_lower_bound`, `main_hittingSet_bounds`.

**Remark 4.5 (Cardinality vs. Coordinate Bit-Length Trade-off).** Theorem 4.4 applies specifically to fixed, non-adaptive black-box test sets universal for $\mathcal{C}_{n,d,s}$ (not to white-box algorithms inspecting program syntax). Moreover, when $(d+1)^n \ge 2s$, the gap between $2s$ and $O(s^3 n \log(d+1))$ is *not* a cardinality-only open problem: evaluating an *uncompressed* Kronecker substitution $(2^j, 2^{j(d+1)}, \dots, 2^{j(d+1)^{n-1}})$ for $0 \le j < 2s$ achieves exact cardinality $2s$, but its coordinate bit-length grows exponentially as $\Omega((d+1)^{n-1})$. Klivans–Spielman prime compression trades a factor of $O(s^2 n \log(d+1))$ in cardinality to collapse coordinate bit-length from exponential to polynomial in $(n,s,\log(d+1))$.

---

## 5. End-to-End Verified Tool and Machine-Checkable Certificates (P4 / T13–T16)

### 5.1 Sound AST and $O(k)$ DAG Static Analysis (T13)

To eliminate manual parameter annotations, `Verification/StaticAnalysis.lean` implements compositional abstract interpretation computing sound upper bounds $(d, s)$:
$$\texttt{const}\;c \mapsto (0,1),\quad \texttt{var}\;i \mapsto (1,1),\quad a \pm b \mapsto (\max(d_1,d_2),\, s_1+s_2),\quad a \times b \mapsto (d_1+d_2,\, s_1 s_2).$$
We provide both AST recursion (`inferBounds`) and a bottom-up $O(k)$ array pass over `SLP n k` without unfolding shared subexpressions (`inferBoundsSLP`, `inferBoundsRootedSLP`), together with joint bounds `combinedBounds` and `combinedBoundsSLP`.

> **Theorem 5.1 (T13: Static Analysis Soundness).**
> For every `P : Program n` and `S : RootedSLP n`:
> 1. $1 \le (\texttt{inferBounds}\;P).2$ and `IsBoundedSparse P (inferBounds P).1 (inferBounds P).2` (`inferBounds_sparsity_pos`, `inferBounds_sound`);
> 2. For every register $i$ of `S.body`, `toMvPolySLP S.body i` is bounded by `inferBoundsSLP S.body i`, and `IsBoundedSparseSLP S (inferBoundsRootedSLP S).1 (inferBoundsRootedSLP S).2` (`inferBoundsSLP_sound`, `inferBoundsRootedSLP_sound`);
> 3. Both $P$ and $Q$ are bounded by `combinedBounds P Q` (`combinedBounds_sound`), and analogously for `combinedBoundsSLP_sound`.

### 5.2 Fast Generator and Unbounded / Budgeted Verifiers (T14–T15)

In `Verification/DifferentialTesting.lean`, `generateHittingSet n d s` computes modular Kronecker weights iteratively via $w_{i+1} = (w_i(d+1)) \bmod p$ (`computeWeights`) in $O(n)$ modular multiplications per prime and constructs each coordinate directly via integer powers of two `((2 ^ (j * w) : Nat) : Rat)` rather than repeated rational exponentiation. Theorem `generateHittingSet_eq` proves exact list equality `generateHittingSet n d s = hittingSet n d s` (and `generateHittingSetDedup_eq` for the deduplicated variant).

Verification outcomes belong to the three-valued inductive type `VerifyResult n` with constructors `equivalent`, `notEquivalent x valP valQ`, and `unknown reason`. We provide:
- **Unbounded verifiers** `verifyEquivalence` (AST) and `verifyEquivalenceSLP` (DAG, never unfolding shared registers), structurally recursive over the generated hitting set and therefore kernel-guaranteed to terminate;
- **Budgeted verifier** `verifyEquivalenceBudgeted budget P Q`, parameterized by `ResourceBudget` (`maxQueries`, `maxPrimes`, `maxCoordBits`), which checks the prime count *before* enumerating primes, checks the worst-case coordinate bit-length $1 + (2s-1)(p_{\max}-1)$, and enforces the query cap—returning `.unknown` whenever any limit is exceeded.

> **Theorem 5.2 (T14–T15: Total Correctness and Budgeted Safety).**
> In `Verification/DifferentialTesting.lean` and `Verification/Correctness.lean`:
> 1. **Unbounded AST total correctness (`verifyEquivalence_total`, `verifyEquivalence_complete`):** For all `P, Q : Program n`, `verifyEquivalence P Q` never returns `.unknown`, returns `.equivalent` iff `ProgramEquivalent P Q`, and whenever it returns `.notEquivalent x a b`, satisfies $a = \operatorname{eval}(P,x)$, $b = \operatorname{eval}(Q,x)$, $a \neq b$, and $\neg \texttt{ProgramEquivalent}\;P\;Q$.
> 2. **Unbounded SLP total correctness (`verifyEquivalenceSLP_total`, `verifyEquivalenceSLP_complete`):** Exact DAG counterpart for `RootedSLP n`.
> 3. **Budgeted soundness (`verifyEquivalenceBudgeted_equivalent_sound`, `verifyEquivalenceBudgeted_notEquivalent_sound`):** For any `budget : ResourceBudget`, if `verifyEquivalenceBudgeted budget P Q` returns `.equivalent` then `ProgramEquivalent P Q`; if it returns `.notEquivalent x a b` then $x$ is a genuine counterexample. Moreover, if `budget.maxQueries = 0`, it always returns `.unknown` (`verifyEquivalenceBudgeted_zero_queries_unknown` in `Verification/DifferentialTesting.lean`).

### 5.3 Machine-Checkable Certificates, TCB Analysis, and Kernel-Verified Examples (T16)

To decouple proof *generation* from proof *checking*, `Verification/Certificate.lean` defines self-contained certificates `EqCertificate n` (storing `degBound`, `sparsityBound`, `primes`, and `records : List (EvalRecord n)`) and `NeqCertificate n` (storing `witness`, `valP`, `valQ`), along with producers (`produceEqCertificate`, `produceNeqCertificate`) and independent Boolean checkers (`checkEq`, `checkNeq`).

> **Theorem 5.3 (T16: Certificate Checker Soundness and Producer Completeness).**
> For all `P, Q : Program n`:
> 1. `checkEq P Q cert = true → ProgramEquivalent P Q` (`checkEq_sound`);
> 2. `checkNeq P Q cert = true → ¬ ProgramEquivalent P Q` (`checkNeq_sound`);
> 3. Every certificate produced by `produceEqCertificate` (resp. `produceNeqCertificate`) passes `checkEq` (resp. `checkNeq`), and a valid certificate is produced whenever $P \equiv Q$ (resp. $P \not\equiv Q$) (`produceEqCertificate_valid`, `produceNeqCertificate_valid`, `produceEqCertificate_of_equiv`, `produceNeqCertificate_of_not_equiv`).

**Trusted Computing Base (TCB).** To trust a certified verdict from `checkEq` or `checkNeq`, one need trust *only*: (1) the Lean 4 kernel checking `checkEq_sound` and `checkNeq_sound`; (2) the semantic definitions `Program`, `eval`, `ProgramEquivalent`; and (3) the checker definitions `checkEq` and `checkNeq` (the latter calls only `eval` and rational equality). All certificate producers, fast iterative generators (`generateHittingSet`), deduplicators, external evaluators, and parallel/GPU harnesses lie *outside* the TCB. Any tampered certificate—underestimated degree/sparsity bounds, altered prime lists, omitted hitting-set points, or fabricated evaluation outputs—is rejected.

**Kernel-verified examples E01–E08 and regressions.** In `tests/Tests/Examples.lean` (472 LOC) and `tests/Tests/Regression.lean` (340 LOC), we prove 86 theorems inside Lean 4 covering all eight roadmap benchmarks E01–E08: $(x+y)^2 = x^2+2xy+y^2$ (E01), $(x+y)^2 \neq x^2+xy+y^2$ (E02), $x-x = 0$ (E03), constant $d=0$ (E04), $x_0 - x_1$ passing on $(1,1)$ yet inequivalent (E05), exact exponential static sparsity blowup `(inferBounds (prodPlusOne k)).2 = 2 ^ k` (`e06_exponential_sparsity_blowup`, E06), seven distinct tampered-certificate rejection proofs (E07a–E07g), and budget exhaustion returning `.unknown` (E08), plus regressions for $n=0$, $n=1$, $d=0$, repeated-squaring SLPs ($x^{2^k}$ in $k+1$ instructions with inferred bounds $(2^k, 1)$), shared DAG SLPs, and concrete lower-bound instantiation (`reg_lower_bound_n2_d1_s2`).

---

## 6. Structured Depth-4 PIT for Variable-Partitioned Programs (P5 / T17–T20)

### 6.1 Motivation: Exponential Sparsity Blowup of Factorized Programs

As formalized in `e06_exponential_sparsity_blowup`, the linear-size factorized program
$$F_m(x_1,\dots,x_m) = \prod_{j=1}^m (x_j + 1)$$
has $O(m)$ arithmetic operations, yet its expanded polynomial has $2^m$ monomials. Consequently, any purely sparse non-adaptive hitting set suffers an $\Omega(2^m)$ lower bound on $F_m$ (Theorem 4.4), and Theorem 3.6 specifically incurs $\Theta(m \cdot 2^{3m})$ points (or $\Theta(m \log(m+1) \cdot 2^{3m})$ under static degree $d = m$). More generally, we study **variable-partitioned depth-4 ($\Sigma\Pi\Sigma\Pi$) sum-of-products programs** over $m$ **known, pairwise disjoint** blocks of $b$ variables (total $n = mb$ variables), formalized in `OpenProblems/StructuredHittingSet.lean` as `BlockSumOfProducts m b k`:
$$F(x^{(0)}, \dots, x^{(m-1)}) = \sum_{i=0}^{k-1} \prod_{j=0}^{m-1} f_{i,j}(x^{(j)}),$$
where each factor $f_{i,j} : \texttt{Program}\;b$ acts solely on block $x^{(j)} \in \mathbb{Q}^b$ and is $(d, s)$-bounded-sparse. Even though each product $\prod_{j=0}^{m-1} f_{i,j}$ can expand to $s^m$ monomials, the block structure enables a deterministic black-box hitting set whose size is **polynomial in $(m, b, s, \log(d+1))$** for every constant top fan-in $k = O(1)$ and whose coordinate bit-length is **polynomial in $(m, b, k, s, \log(d+1))$** (logarithmic in $d$). Throughout this section, expressions such as $s - 1$ and $k - 1$ denote truncated natural-number subtraction $\max(a - b, 0)$, matching Lean 4's `Nat.sub`.

### 6.2 Purely Algebraic Descartes' Rule of Signs over $\mathbb{Q}$

A key obstruction in constructing small-bit-length hitting sets for products and sums of high-degree sparse polynomials is avoiding the positive roots of many univariate factors simultaneously without paying a polynomial factor in the degree $d$ (which can be $nd(p-1)$ after modular substitution). Over any ordered field such as $\mathbb{Q}$, Descartes' Rule of Signs bounds the number of positive roots of a sparse univariate polynomial by its *sparsity* minus one, completely independent of its degree.

In `HittingSet/Univariate.lean`, we formalize a 100% algebraic, calculus-free proof of Descartes' Rule of Signs over $\mathbb{Q}$ (requiring no real numbers, continuity, or Rolle's theorem):
1. Define `signVariations` on nonzero coefficient sequences and `UniPoly.signVariations` on sparse `UniPoly`, showing `p.signVariations + 1 ≤ p.sparsity` for $p \neq 0$ (`uniPoly_signVariations_add_one_le_sparsity`).
2. Prove the elementary algebraic sign-variation step lemma (Laguerre/Gauss/Wang): for every $q \neq 0$ and $r > 0$ in $\mathbb{Q}$,
   $$q.\texttt{signVariations} + 1 \le \bigl((X - \texttt{const}\;r) \cdot q\bigr).\texttt{signVariations} \qquad (\texttt{signVariations\_mul\_X\_sub\_pos}).$$
3. Factor out distinct positive roots inductively via polynomial division in $\mathbb{Q}[t]$ to obtain:

> **Theorem 6.1 (Algebraic Descartes' Rule of Signs and Simultaneous Positive Non-Root Lemma).**
> For any nonzero `p : UniPoly` and any duplicate-free list `rs` of positive rationals with $p.\operatorname{eval}(r) = 0$ for all $r \in rs$:
> $$|rs| \le p.\texttt{signVariations} < p.\operatorname{sparsity} \qquad (\texttt{card\_pos\_roots\_le\_signVariations},\; \texttt{card\_pos\_roots\_lt\_sparsity}).$$
> Consequently, writing $\texttt{posNatPoints}(M) = [1, 2, \dots, M] \subset \mathbb{Q}$:
> - Every nonzero $m$-sparse `p : UniPoly` is nonzero at some $t \in \texttt{posNatPoints}(m)$ (`exists_pos_witness`);
> - Every list `ps` of nonzero $s$-sparse univariate polynomials admits a single simultaneous non-root $u \in \texttt{posNatPoints}(|ps|(s-1)+1)$ (`exists_simultaneous_pos_nonroot`).

### 6.3 Simultaneous Product Hitting Sets (T17 / P5.1)

As a warm-up for $k = 1$ (without even requiring disjoint blocks), `OpenProblems/ProductStructure.lean` proves the integral-domain characterization $\prod_j f_j = 0 \iff \exists j,\, f_j = 0$ (`mvPolyProd_eq_zero_iff`) and constructs a black-box hitting set for arbitrary products of at most $m$ factors in $n$ variables, each $(d,s)$-bounded-sparse:
$$\texttt{prodHittingSet}(n,m,d,s) = \bigl[\,\texttt{substPoint}(n,d,p,u) \;\big|\; p \in \texttt{firstPrimes}(\texttt{familyPrimeCount}(m,n,d,s)),\; u \in \texttt{posNatPoints}(m(s-1)+1)\,\bigr].$$

> **Theorem 6.2 (T17: Simultaneous Black-Box Product Hitting Set).**
> For any list `fs` of at most $m$ polynomials in `MvPoly n` that are each $(d,s)$-bounded-sparse,
> $$\texttt{mvPolyProd}\;fs = 0 \iff \forall x \in \texttt{prodHittingSet}(n,m,d,s),\; (\texttt{mvPolyProd}\;fs).\operatorname{eval}(x) = 0,$$
> with exact polynomial cardinality $\texttt{familyPrimeCount}(m,n,d,s)\cdot(m(s-1)+1)$ (`prodHittingSet_complete`, `prodHittingSet_length`).

*Proof idea.* If $\prod f_j \neq 0$, every $f_j \neq 0$. By Theorem 3.3(2), a single prime $p$ simultaneously separates the monomial supports of all $f_j$, preserving non-zeroness and $s$-sparsity of every $g_j = \texttt{substPoly}(d,p,f_j)$. By Theorem 6.1, a single $u \in \{1,\dots,m(s-1)+1\}$ simultaneously avoids all positive roots of all $g_j$, so $\prod g_j(u) \neq 0$.

### 6.4 Additive Cancellation and Inductive Hamming-Ball Elimination (T18 / P5.2)

When $k \ge 2$, individual product terms can be nonzero yet cancel identically in $\sum_{i=0}^{k-1} \prod_{j=0}^{m-1} G_{i,j}(t_j)$ over $m$ disjoint univariate variables $t_0,\dots,t_{m-1}$. Even testing along the diagonal $t_0 = \dots = t_{m-1}$ fails: e.g., $t_0(t_1+1) - (t_0+1)t_1 = t_0 - t_1 \neq 0$ vanishes identically on $t_0 = t_1$.

In `OpenProblems/Cancellation.lean` (1,373 LOC), we first establish an exact structural characterization for $k = 2$:

> **Theorem 6.3 (T18: $k=2$ Structural Cancellation Proportionality).**
> If `a, b : Fin m → UniPoly` satisfy $a_j \neq 0$, $b_j \neq 0$ for all $j$, and $\prod_{j=0}^{m-1} a_j(t_j) = \prod_{j=0}^{m-1} b_j(t_j)$ in $\mathbb{Q}[t_0,\dots,t_{m-1}]$, then there exist nonzero scalars $\lambda_0,\dots,\lambda_{m-1} \in \mathbb{Q}^\times$ such that $a_j = \lambda_j \cdot b_j$ for all $j$ and $\prod_{j=0}^{m-1} \lambda_j = 1$ (`two_product_cancellation_proportional`).

For general $k \ge 1$, we define the computable **Hamming ball** $\texttt{hammingBall}(m, r, u, V) \subseteq \mathbb{Q}^m$ consisting of all points $t \in (\{u\} \cup V)^m$ that differ from the constant base point $(u,\dots,u)$ in at most $r$ coordinates, proved to satisfy $|\texttt{hammingBall}(m,r,u,V)| \le (m|V| + 1)^r$ (`hammingBall_length_le`).

> **Theorem 6.4 (T18: Inductive Hamming-Ball Row Elimination).**
> Let $F(t_0,\dots,t_{m-1}) = \sum_{i=0}^{k-1} \prod_{j=0}^{m-1} G_{i,j}(t_j)$ (`sumProdMvPoly G`) where each `G i j : UniPoly` has sparsity at most $s$.
> 1. If $u \in \mathbb{Q}$ satisfies $G_{i,j}(u) \neq 0$ for every nonzero $G_{i,j}$, and $F$ vanishes on $\texttt{hammingBall}(m, k-1, u, \texttt{posNatPoints}(ks))$, then $F = 0$ (`sumProdMvPoly_eq_zero_of_hammingBall`).
> 2. Quantifying over $u \in \texttt{posNatPoints}(km(s-1)+1)$ eliminates the unknown $u$: if $F$ vanishes on $\texttt{hammingBall}(m, k-1, u, \texttt{posNatPoints}(ks))$ for all $u \in \{1,\dots,km(s-1)+1\}$, then $F = 0$ (`sumProdMvPoly_eq_zero_of_hammingBall_all_u`).

*Proof sketch of Theorem 6.4.* We prove a weighted version $\sum_{i=0}^{k-1} w_i \prod_{j=0}^{m-1} G_{i,j}(t_j)$ (`sumProdMvPolyWeighted_eq_zero_of_hammingBall`) by lexicographic induction on $(k, m)$:
- If $k=0$ (empty sum) or $m=0$ (constant sum tested at the unique empty point), the claim is immediate; if $G_{0,0} = 0$, drop row $0$ and apply the outer IH on $k-1$.
- Otherwise, for row $0$ and coordinate $0$, we know $G_{0,0}(u) \neq 0$. Setting $t_0 = u$ reduces $m$ to $m-1$ while staying inside the radius-$(k-1)$ ball, so by the inner induction on $m$, the slice $F(u, t') \equiv 0$.
- For any $v \in V = \texttt{posNatPoints}(ks)$, consider the row-eliminated $(k-1)$-term polynomial in $m-1$ variables:
  $$H_v(t') = G_{0,0}(u)\,F(v, t') - G_{0,0}(v)\,F(u, t') = \sum_{i=1}^{k-1} w_i\bigl(G_{0,0}(u)G_{i,0}(v) - G_{0,0}(v)G_{i,0}(u)\bigr) \prod_{j=1}^{m-1} G_{i,j}(t_j).$$
  For any $t'$ in the radius-$(k-2)$ Hamming ball in $\mathbb{Q}^{m-1}$, prepending $v$ stays within radius $(k-2)+1 = k-1$ in $\mathbb{Q}^m$, so $F(v, t') = 0$ and $F(u, t') = 0$, hence $H_v(t') = 0$. By the outer induction hypothesis on $k-1$, $H_v \equiv 0$ identically.
- Extracting the coefficient of any tail monomial $\alpha \in \mathbb{N}^{m-1}$ in $H_v \equiv 0$ (using $F(u, t') \equiv 0$) yields $G_{0,0}(u)\cdot c_\alpha(v) = 0$ for all $v \in V$, where $c_\alpha(t_0) = \sum_{i=0}^{k-1} w_i \bigl(\prod_{j=1}^{m-1} [t_j^{\alpha_j}]G_{i,j}\bigr) G_{i,0}(t_0)$ is a univariate polynomial in $t_0$ of sparsity at most $ks$. Since $G_{0,0}(u) \neq 0$, $c_\alpha$ vanishes at all $ks$ positive integers $V = \{1,\dots,ks\}$, so $c_\alpha \equiv 0$ by Descartes' Rule of Signs (Theorem 6.1). Thus every monomial coefficient of $F$ is zero.

### 6.5 Simultaneous Block Substitution, Structured Hitting Set, Complexity, and T20 (T19a–T20)

To lift Theorem 6.4 from univariate factors to multivariate blocks $x^{(j)} \in \mathbb{Q}^b$, `OpenProblems/StructuredHittingSet.lean` applies a single modular Kronecker weight map $\texttt{blockSubstPoint}(m,b,d,p,t)_{j,r} = t_j^{(d+1)^r \bmod p}$ uniformly across every block $j \in \mathrm{Fin}\;m$, mapping each $b$-variate factor $f_{i,j}$ to $G_{i,j}(t_j) = \texttt{substPoly}(d,p,f_{i,j})$ (`blockSubstFactors`).

> **Theorem 6.5 (T19a: Collision-Free Block Substitution under Arbitrary Cancellation).**
> Let `F : BlockSumOfProducts m b k` have $(d,s)$-bounded-sparse factors and satisfy `toMvPolyBlockSOP F ≠ 0`. There exists a single prime $p \in \texttt{firstPrimes}(\texttt{familyPrimeCount}(m,b,d,ks))$ such that `sumProdMvPoly (blockSubstFactors d p F) ≠ 0` (`blockSubst_ne_zero_of_collision_free`, `exists_prime_blockSubst_ne_zero`).

*Key subtlety.* Separating each factor's support individually is insufficient because monomials from *different* terms $i_1 \neq i_2$ in block $j$ could collide after substitution and create spurious cancellation. Instead, for each block $j$, we form the *union* of supports $\bigcup_{i=0}^{k-1} \operatorname{supp}(f_{i,j})$ of size at most $ks$, and apply Theorem 3.3(2) across the $m$ blocks. Then for any surviving monomial $M_0$ of $F$, its blockwise substituted exponent vector $E_0$ receives contributions from *only* those monomials matching $M_0$ in every block, preserving its exact nonzero coefficient.

Combining Theorems 6.4 and 6.5, we define the structured universal hitting set
$$H^{\mathrm{struct}}_{m,b,d,s,k} = \texttt{structuredHittingSet}\;m\;b\;d\;s\;k$$
by iterating over $p \in \texttt{firstPrimes}(\texttt{familyPrimeCount}(m,b,d,ks))$, $u \in \texttt{posNatPoints}(km(s-1)+1)$, and $t \in \texttt{hammingBall}(m, k-1, u, \texttt{posNatPoints}(ks))$, and emitting $\texttt{blockSubstPoint}(m,b,d,p,t)$.

> **Theorem 6.6 (T19b–T19c: Structured Hitting-Set Completeness, Size, and Bit-Length).**
> For every `F : BlockSumOfProducts m b k` with $(d,s)$-bounded-sparse factors:
> 1. **Completeness (`structuredHittingSet_complete`):**
>    $$(\forall x,\; \texttt{evalBlockSOP}\;F\;x = 0) \iff \forall x \in H^{\mathrm{struct}}_{m,b,d,s,k},\; \texttt{evalBlockSOP}\;F\;x = 0.$$
> 2. **Cardinality (`structuredHittingSet_length_le`):**
>    $$\bigl|H^{\mathrm{struct}}_{m,b,d,s,k}\bigr| \le \texttt{familyPrimeCount}(m,b,d,ks)\cdot \bigl(km(s-1)+1\bigr)\cdot (mks + 1)^{k-1}.$$
>    For any constant $k = O(1)$, this is $\operatorname{poly}(m, b, s, \log(d+1))$, completely eliminating the $s^m$ expansion blowup.
> 3. **Coordinate magnitude and bit-length (`structuredHittingSet_coord_bound`, `structuredHittingSet_bitWidth_bound`):** Every coordinate of every point in $H^{\mathrm{struct}}_{m,b,d,s,k}$ is a positive integer $v$ with binary bit-length at most
>    $$\bigl(\operatorname{bitWidth}(B_{\max}) + 1\bigr)\cdot(P_{\max} - 1) + 1 = \operatorname{poly}(m, b, k, s, \log(d+1)),$$
>    where $B_{\max} = \max(km(s-1)+1,\, ks)$ and $P_{\max} = 8 K'(\operatorname{bitWidth}(K')+1)$ with $K' = \texttt{familyPrimeCount}(m,b,d,ks)$.

Finally, forming the difference $P - Q$ by negating the first block factor of each term in $Q$ (`BlockSumOfProducts.sub`) preserves $(d,s)$-bounded-sparsity of every factor and yields the extended differential testing equivalence theorem:

> **Theorem 6.7 (T20: Extended Equivalence for Variable-Partitioned Depth-4 and Factorized Programs).**
> Let `P : BlockSumOfProducts m b k₁` and `Q : BlockSumOfProducts m b k₂` have $(d,s)$-bounded-sparse factors.
> 1. **General $k_1, k_2$ (`block_differential_testing_complete`, `main_structured_depth4_complete`):**
>    $$(\forall x,\; \texttt{evalBlockSOP}\;P\;x = \texttt{evalBlockSOP}\;Q\;x) \iff \forall x \in H^{\mathrm{struct}}_{m,b,d,s,k_1+k_2},\; \texttt{evalBlockSOP}\;P\;x = \texttt{evalBlockSOP}\;Q\;x.$$
> 2. **Factorized specialization $k_1 = k_2 = 1$ (`factorized_differential_testing_complete`, `structuredHittingSet_length_le_two`):** For $P(x) = \prod_{j=0}^{m-1} P_j(x^{(j)})$ and $Q(x) = \prod_{j=0}^{m-1} Q_j(x^{(j)})$ (such as E06), equivalence over $\mathbb{Q}^{mb}$ is equivalent to agreement on $H^{\mathrm{struct}}_{m,b,d,s,2}$ of size at most
>    $$\texttt{familyPrimeCount}(m,b,d,2s)\cdot(2m(s-1)+1)\cdot(2ms+1) = O\bigl(m^3 b s^4 \log(d+1) + m^2 s^2 + 1\bigr).$$

### 6.6 Comparative Positioning Against the PIT and Formalization Literature

To situate Theorems 6.2–6.7 honestly within algebraic complexity theory and interactive theorem proving, the table below compares our P5 result with closely related work ($n=mb$ variables, top fan-in $k$, $m$ blocks of size $b$, factor sparsity $s$, individual degree $d$):

| Work | Circuit / Model | Access / Field | Hitting-Set Size / Time | Key Contrast with Our P5 |
|---|---|---|---|---|
| Raz–Shpilka [RazShpilka2005] | Non-comm. ABP / set-multilinear | White-box, arbitrary $\mathbb{F}$ | $\operatorname{poly}(n, w, d)$ | White-box linear algebra; polynomial in $d$; non-commutative / set-multilinear. |
| Kayal–Saxena [KayalSaxena2007], Karnin–Shpilka [KarninShpilka2011], Saxena [Saxena2008] | $\Sigma\Pi\Sigma(k)$ depth-3; diagonal circuits | White- & black-box | $d^{O(k)}$ / $\operatorname{poly}(n,d)$ (diag.) | Depth-3 (linear factors) or powers of linear forms; polynomial in $d$, not $\log(d+1)$. |
| Agrawal–Saha–Saxena [AgrawalSahaSaxena2013] | Set-depth-4 ($\Sigma\Pi\Sigma\Pi$, *unknown* partition) | Black-box, any/large $\mathbb{F}$ | Quasi-poly. $\exp((\Delta^2 \log S)^{\Delta-1}) = S^{O(\log^2 S)}$ ($\Delta=4$, formula size $S$) | *Strictly more general* partition (unknown); polynomial in $d$; quasi-poly. vs. our poly. for $k=O(1)$. |
| Forbes–Shpilka [ForbesShpilka2012, ForbesShpilka2013], FSS [ForbesSaptharishiShpilka2014], AGKS [AgrawalGurjarKorwarSaxena2015], GKST [GurjarKorwarSaxenaThierauf2017], Guo–Gurjar [GuoGurjar2020] | Known-/unknown-order ROABP, sum of ROABPs | Black-box, arbitrary/large $\mathbb{F}$ | Quasi-poly. $(ndw)^{O(\log n)}$ (known/unknown order); improved to $\operatorname{poly}(d)(nw)^{O(\log n / \max(1,\log\log n - \log\log w))}$ [GuoGurjar2020] (poly. for small-width any-order ROABPs) | Width-$k$ ROABP generalizes $k$-sum of block products, *but* ROABP bounds scale polynomially in $d$; our P5 achieves $\log(d+1)$ via Descartes over $\mathbb{Q}$, at the cost of $(mks)^{O(k)}$ in $k$. |
| Shpilka–Volkovich [ShpilkaVolkovich2015] | Read-once formulas | Black-box | $\operatorname{poly}(n)$ / $n^{O(k)}$ | Multilinear read-once ($d=1$); handles sums of $k$ read-once formulas. |
| Dutta–Dwivedi–Saxena [DuttaDwivediSaxena2021] | $\Sigma\Pi\Sigma\Pi(k)$ with *overlapping* vars | White- / black-box | Quasi-poly. / sub-exp. (under structural params) | *Strictly harder* overlapping-variable setting; no disjoint block restriction. |
| Koiran [Koiran2011] | Real $\tau$-Conjecture (univariate $\Sigma\Pi\Sigma\Pi$, high-deg. sparse) | Algebraic / real roots | Conditional (conjecture) | Uses real-root counting (Descartes-like) for univariate $\Sigma\Pi\Sigma\Pi$ circuits; ours is unconditional because blocks are known and disjoint. |
| Kim–Tan [KimTan2023] | Schwartz–Zippel (Isabelle/HOL) | Probabilistic | Randomized PIT | Mechanizes probabilistic PIT [DeMilloLipton1978, Zippel1979, Schwartz1980], not deterministic hitting sets. |
| CSLib [BarrettEtAl2026CSLib] | Lean CS library (Mathlib ecosystem) | General CS | N/A (general CS library) | Relies on Mathlib; does not provide our end-to-end verified differential tester, certificates, or P5 depth-4 hitting set. |
| **This work (P5)** | **Known disjoint-block $\Sigma\Pi\Sigma\Pi(k)$** | **Black-box (known blocks), $\mathbb{Q}$** | $\operatorname{poly}(m,b,s,\log(d+1))\cdot(mks)^{O(k)}$ | **Logarithmic in $d$ (both size and bit-length), zero-dependency Lean 4 mechanized; limited to known disjoint blocks, $k=O(1)$, ordered char. $0$.** |

In short, P5 is *not* a breakthrough on general depth-4 PIT (where variables overlap arbitrarily [AgrawalVinay2008, DuttaDwivediSaxena2021] or partitions are unknown [AgrawalSahaSaxena2013]), nor does it match the quasi-polynomial dependence $(ndk)^{O(\log n)}$ on top fan-in $k$ of black-box ROABP hitting sets [ForbesShpilka2013, AgrawalGurjarKorwarSaxena2015, GuoGurjar2020] (or the white-box polynomial dependence of Raz–Shpilka [RazShpilka2005]) when $d$ is small. Rather, its distinctive combination is: (i) eliminating the polynomial dependence on degree $d$ down to $\log(d+1)$ in both hitting-set size and coordinate bit-length by pairing Klivans–Spielman prime compression with Descartes' Rule of Signs over $\mathbb{Q}$; (ii) complete, zero-dependency Lean 4 mechanization from first principles; and (iii) direct integration into a differential testing framework resolving the E06 exponential-sparsity bottleneck.

---

## 7. Zero-Dependency Lean 4 Mechanization and Cross-Verification

### 7.1 Codebase Architecture, Metrics, and Axiom Audit

The entire formalization compiles under `leanprover/lean4:v4.36.0` with `"packages": []` in `lake-manifest.json`—zero Mathlib or third-party dependencies—and strict compiler options (`autoImplicit = false`, `relaxedAutoImplicit = false`). Exact measured file counts, line counts, and theorem-to-roadmap mappings (in addition to the 258 definitions, structures, inductives, and abbreviations, the library defines 2 typeclasses and 22 instances):

| Module / Directory | LOC | Tasks | Key Formalized Definitions and Theorems |
|---|---:|---|---|
| `Algebra/PolyCore.lean` | 2,622 | L3 | `Monomial`, `SparseAssoc`, `MvPoly`, `UniPoly`, integral domain (`MvPoly.mul_eq_zero`) |
| `Semantics/Syntax.lean` | 79 | T01 | `Program`, `SLPInstr`, `SLP`, `RootedSLP`, `RootedSLP.toProgram` |
| `Semantics/Evaluation.lean` | 93 | T01 | `eval`, `evalSLP`, `evalRootedSLP`, `evalRootedSLP_eq_eval_toProgram` |
| `Semantics/PolynomialSemantics.lean` | 118 | T01 | `toMvPoly`, `toMvPolyRootedSLP`, `eval_eq_polynomial_eval` |
| `Semantics/Equivalence.lean` | 292 | T02 | `mvPoly_eq_zero_of_eval_eq_zero_all`, `equiv_iff_polynomial_sub_eq_zero` |
| `Algebra/Sparsity.lean` | 102 | T03 | `IsBoundedSparse`, `program_diff_isBoundedSparse`, `slp_diff_isBoundedSparse` |
| `Algebra/Kronecker.lean` | 247 | T04 | `kroneckerEncode`, `bitWidth`, `kroneckerEncode_injective`, `kroneckerEncode_lt_two_pow` |
| `Algebra/PrimeSeparation.lean` | 1,528 | T05–T06 | `isPrimeBool_iff`, `card_prime_divisors_le`, `firstPrimes_le_bound`, `exists_separating_prime`, `exists_separating_prime_family` |
| `Algebra/Substitution.lean` | 276 | T07 | `weight`, `substPoly`, `eval_substPoly`, `exists_prime_substPoly_ne_zero` |
| `Algebra/Vandermonde.lean` | 540 | T08 | `vandermonde_eq_zero_of_distinct`, `vandermondeProd_ne_zero` |
| `HittingSet/Univariate.lean` | 1,074 | T09, P5 | `uni_sparse_pit_complete`, `signVariations_mul_X_sub_pos`, `card_pos_roots_lt_sparsity`, `exists_simultaneous_pos_nonroot` |
| `HittingSet/Multivariate.lean` | 90 | P2.5 | `testPoint`, `hittingSet`, `mem_hittingSet_iff` |
| `HittingSet/Completeness.lean` | 159 | T10, P0 | `hittingSet_complete`, `differential_testing_complete`, `slp_differential_testing_complete` |
| `HittingSet/UpperBound.lean` | 230 | T11 | `hittingSet_length_eq`, `hittingSet_length_le_poly`, `hittingSetDedup_length_le` |
| `HittingSet/EncodingComplexity.lean` | 421 | T11B | `pMax_le_poly`, `coordBitLength_le`, `totalEncodingBits_le_poly`, `CostModel`, `hittingSet_totalVerifyCost_le` |
| `Algebra/LinearNullspace.lean` | 153 | T12 | `exists_nonzero_kernel_vec`, `exists_nonzero_kernel_vec_list` |
| `HittingSet/LowerBound.lean` | 470 | T12 | `allBoundedMonomials`, `programOfMvPoly`, `exists_indistinguishable_pair_of_lt`, `hitting_set_lower_bound` |
| `Verification/StaticAnalysis.lean` | 346 | T13 | `inferBounds`, `inferBoundsSLP`, `inferBounds_sound`, `inferBoundsRootedSLP_sound` |
| `Verification/DifferentialTesting.lean` | 413 | T14–T15 | `generateHittingSet_eq`, `verifyEquivalence`, `verifyEquivalenceSLP`, `verifyEquivalenceBudgeted` |
| `Verification/Correctness.lean` | 217 | T15a–d | `verifyEquivalence_total`, `verifyEquivalenceSLP_total`, `verifyEquivalenceBudgeted_equivalent_sound` |
| `Verification/Certificate.lean` | 335 | T16 | `EqCertificate`, `NeqCertificate`, `checkEq_sound`, `checkNeq_sound`, `produceEqCertificate_valid` |
| `OpenProblems/ProductStructure.lean` | 241 | T17 | `mvPolyProd_eq_zero_iff`, `prodHittingSet_complete`, `prodHittingSet_length` |
| `OpenProblems/Cancellation.lean` | 1,373 | T18 | `hammingBall`, `two_product_cancellation_proportional`, `sumProdMvPoly_eq_zero_of_hammingBall_all_u` |
| `OpenProblems/StructuredHittingSet.lean` | 1,213 | T19–T20 | `BlockSumOfProducts`, `blockSubst_ne_zero_of_collision_free`, `structuredHittingSet_complete`, `structuredHittingSet_bitWidth_bound`, `block_differential_testing_complete`, `factorized_differential_testing_complete` |
| `MainTheorem.lean` & root | 131 | P0–P5 | Top-level exports (`VerifiedDifferentialTesting.lean`: 37 LOC; `MainTheorem.lean`: 94 LOC) |
| **Library Subtotal (26 files)** | **12,763** | **T01–T20** | **798 theorems, 210 definitions/structures/inductives/abbrevs** |
| `tests/Tests/Examples.lean` | 472 | E01–E08 | Kernel-verified proofs of E01–E08 and 7 tampered-certificate rejections |
| `tests/Tests/Regression.lean` | 340 | Reg. | $n=0$, $n=1$, $d=0$, repeated-squaring SLP, shared DAG, budget, lower bound |
| **Total Lean Codebase (28 files)** | **13,575** | **All** | **884 theorems, 258 definitions/structures/inductives/abbrevs (plus 2 classes, 22 instances); 0 `sorry`, 0 custom `axiom`, 0 `native_decide`** |

**Axiom audit.** Running `#print axioms` on every top-level theorem in `MainTheorem.lean` (`main_differential_testing_complete`, `main_slp_differential_testing_complete`, `main_hittingSet_bounds`, `main_end_to_end_verifier`, `main_structured_depth4_complete`) as well as `totalEncodingBits_le_poly`, `hittingSet_totalVerifyCost_le`, and `structuredHittingSet_bitWidth_bound` confirms that every proof depends *exclusively* on Lean 4's three standard foundational axioms:
`[propext, Classical.choice, Quot.sound]`,
with zero `sorry`, zero `admit`, zero custom `axiom`, and zero `native_decide`.

### 7.2 Lean–Python Cross-Verification and Certificate Scope

To benchmark large instances at practical speeds while mirroring the exact mathematical constructions proved in Lean 4, we implement an exact-rational Python reference artifact (`experiments/`: 10 files, 4,469 LOC) using `fractions.Fraction` (arbitrary-precision exact rational arithmetic, never floating point), validated by 22 `pytest` unit and property tests (`experiments/tests/test_vdt.py`, 813 LOC). Every algorithmic parameter—$L = n\lceil\log_2(d+1)\rceil$, $K = \binom{2s}{2}L+1$, modular weights $(d+1)^i \bmod p$, P5 family prime count $m\binom{ks}{2}b\lceil\log_2(d+1)\rceil+1$, positive integer anchors $\{1,\dots,km(s-1)+1\}$, and radius-$(k-1)$ Hamming balls over $\{1,\dots,ks\}$—matches the Lean specification identically.

We explicitly note one architectural distinction between the two artifacts: for P4 (sparse programs), independent certificate checking (`checkEq`, `checkNeq`) is *both* formally proved sound in Lean 4 (`Verification/Certificate.lean`) and mirrored in Python (`check_eq_certificate`, `check_neq_certificate`); for P5 (variable-partitioned depth-4 programs), the completeness and equivalence theorems (`block_differential_testing_complete`, `factorized_differential_testing_complete`) are formally proved in Lean 4, while the executable JSON-serializable structured certificate checker (`BlockEqCertificate`, `check_block_eq_certificate`) is implemented and tested in the Python reference artifact (`experiments/vdt/certificate.py`). Mechanizing `check_block_eq_certificate` directly in Lean 4 is straightforward future work.

---

## 8. Empirical Evaluation

All empirical measurements are taken directly from `experiments/results/benchmark_results.json`, produced by `experiments/run_benchmarks.py` using exact rational arithmetic (`fractions.Fraction`), deterministic RNG seed `20261212`, and total end-to-end execution time 38.70 s (38.7035 s). Every produced certificate in all suites was independently checked and passed (`cert_valid = true`).

### 8.1 Suite A: End-to-End Comparative Benchmarks (15 Cases)

Suite A compares five methods across 15 benchmark pairs covering E01–E06, shared DAG cancellation, high-degree sparse SLPs ($n=4, d=16, s=2$), and structured P5 depth-4 benchmarks (including diagonal-vanishing inequivalent instances and multi-variable blocks $(x_0^8+x_1^8)(x_2^8+x_3^8)$):
1. exact symbolic polynomial expansion (limit 100,000 terms);
2. Cartesian interpolation grid $\{0,\dots,d\}^n$ (query cap 20,000);
3. random differential testing (200 rational samples, strictly *refutation-only*);
4. P0 sparse deterministic hitting set (deduplicated, budget 20,000 queries, 5,000 primes, 5.0 s); and
5. P5 structured deterministic hitting set (deduplicated, budget 50,000 queries, 5,000 primes, 5.0 s) on the 7 block-structured cases.

| Case | Exp. | Stat. $(d,s)$ | True $(d,s)$ | Expand | Grid | Rand. (200) | P0 Sparse (Q / Time / Cert / Chk) | P5 Structured (Q / Time / Cert / Chk) |
|---|---|---:|---:|---|---|---|---|---|
| `E01_sq_sum_eq` | Eq | (2, 4) | (2, 3) | 0.20 ms | Eq (9q, 0.47 ms) | NoCE | Eq (22q, 30.12 ms, 1,304 B, 0.77 ms) | N/A |
| `E02_sq_sum_neq` | Neq | (2, 4) | (2, 3) | 0.15 ms | Neq (5q, 0.21 ms) | Neq (1q) | Neq (1q, 0.54 ms, 113 B, 0.02 ms) | N/A |
| `E03_zero_cancel` | Eq | (1, 2) | (0, 0) | 0.03 ms | Eq (2q, 0.06 ms) | NoCE | Eq (4q, 1.18 ms, 230 B, 0.05 ms) | N/A |
| `E04_const_d0` | Eq | (0, 1) | (0, 1) | 0.02 ms | Eq (1q, 0.04 ms) | NoCE | Eq (2q, 0.19 ms, 191 B, 0.03 ms) | N/A |
| `E05_x1_minus_x2` | Neq | (1, 2) | (1, 2) | 0.04 ms | Neq (2q, 0.07 ms) | Neq (1q) | Neq (2q, 0.16 ms, 113 B, 0.01 ms) | N/A |
| `SLP_dag_cancel_eq` | Eq | (2, 7) | (0, 0) | 0.12 ms | Eq (9q, 0.36 ms) | NoCE | Eq (40q, 160.79 ms, 3,082 B, 2.84 ms) | N/A |
| `SLP_hd_n4_d16_eq` | Eq | (16, 2) | (16, 2) | 0.19 ms | Unk (20k/83,521) | NoCE | Eq (364q, 53.60 ms, 515,108 B, 15.06 ms) | N/A |
| `SLP_hd_n4_d16_neq` | Neq | (16, 2) | (16, 2) | 0.22 ms | Neq (3q, 0.19 ms) | Neq (1q) | Neq (2q, 0.67 ms, 149 B, 0.02 ms) | N/A |
| `E06_prod_m4_eq` | Eq | (4, 16) | (1, 16) | 0.56 ms | Eq (625q, 34.95 ms) | NoCE | Unk (962q / 190,496) | Eq (137q, 131.36 ms, 6,250 B, 6.08 ms) |
| `E06_prod_m6_eq` | Eq | (6, 64) | (1, 64) | 2.10 ms | Unk (20k/117,649) | NoCE | Unk (8,701q / 18,727,040) | Eq (301q, 431.32 ms, 17,637 B, 19.37 ms) |
| `E06_prod_m6_neq` | Neq | (6, 64) | (1, 64) | 1.78 ms | Neq (1q, 0.08 ms) | Neq (1q) | Neq (1q, 1,553.52 ms, 171 B, 0.05 ms) | Neq (1q, 0.44 ms, 171 B, 0.04 ms) |
| `P5_k2_diag_vanish_neq` | Neq | (2, 2) | (1, 2) | 0.10 ms | Neq (2q, 0.11 ms) | Neq (1q) | Neq (5q, 0.41 ms, 113 B, 0.01 ms) | Neq (2q, 0.50 ms, 113 B, 0.02 ms) |
| `P5_k3_cancel_eq` | Eq | (3, 16) | (1, 8) | 0.41 ms | Eq (64q, 3.14 ms) | NoCE | Eq (218q, 3,480.65 ms, 38,156 B, 56.16 ms) | Eq (724q, 2,192.06 ms, 27,427 B, 52.70 ms) |
| `P5_k3_diag_vanish_neq` | Neq | (3, 6) | (1, 5) | 0.29 ms | Neq (2q, 0.12 ms) | Neq (1q) | Neq (24q, 4.61 ms, 131 B, 0.02 ms) | Neq (7q, 1.53 ms, 127 B, 0.03 ms) |
| `P5_mv_d8_eq` | Eq | (16, 4) | (8, 4) | 0.39 ms | Unk (20k/83,521) | NoCE | Eq (3,928q, 1,948.66 ms, 33.91 MB, 1,248.64 ms) | Eq (121q, 160.48 ms, 8,159 B, 6.78 ms) |

*(Abbreviations: Eq = `Equivalent`, Neq = `NotEquivalent`, Unk = `Unknown`, NoCE = `NoCounterexampleFound (Incomplete)`, q = queries evaluated, Chk = independent certificate check time. For `Unknown` rows, "$a / b$" denotes evaluated queries / theoretical hitting-set size.)*

Key observations from Suite A:
1. **Zero soundness violations:** Every `Equivalent` and `NotEquivalent` verdict matches ground truth, and random testing never claims `Equivalent` on any of the 9 equivalent cases.
2. **High-degree sparse advantage over grids:** On `SLP_hd_n4_d16_eq` ($x_0^{16}+x_3^{16}$), the full grid requires $17^4 = 83{,}521$ points and times out at its 20,000-query cap (`Unknown`), whereas P0 Sparse proves equivalence in 364 deduplicated queries (53.60 ms, certificate checked in 15.06 ms).
3. **Structured P5 rescues E06 where both Grid and P0 fail:** On `E06_prod_m6_eq` ($\prod_{j=1}^6 (x_j+1)$), static bounds $(6, 64)$ cause Grid (117,649 points) and P0 Sparse (18,727,040 theoretical points, max coordinate 43,562 bits) to exhaust their budgets (`Unknown`). P5 Structured proves equivalence in 301 deduplicated queries (431.32 ms, max coordinate 4 bits, 17,637 B certificate checked in 19.37 ms).
4. **Massive certificate and coordinate-bit compression on multi-variable high-degree blocks:** On `P5_mv_d8_eq` ($(x_0^8+x_1^8)(x_2^8+x_3^8)$), P5 reduces queries by $32.5\times$ ($3{,}928 \to 121$), maximum coordinate bit-length by $818\times$ ($17{,}179 \to 21$ bits), total time by $12.1\times$ ($1{,}948.66 \to 160.48$ ms), certificate size by $4{,}157\times$ ($33{,}913{,}155\text{ B} \to 8{,}159\text{ B}$), and certificate checking time by $184\times$ ($1{,}248.64 \to 6.78$ ms).
5. **Honest comparison with symbolic expansion on tiny dense cases:** On tiny benchmarks like E01–E06 ($m \le 6$), direct symbolic expansion runs in 0.02–2.10 ms because the expanded polynomial has at most 64 terms. Black-box PIT targets regimes where symbolic expansion is infeasible (black-box oracles, or large $m$ where $2^m$ terms exceed memory).

### 8.2 Suite B: High-Degree Sparse Scaling ($n = 4, s = 2$, up to $d = 65{,}536$)

Suite B scales the repeated-squaring sparse SLP $x_0^d + x_3^d$ ($n=4, s=2$) from $d=2$ to $d=65{,}536$, running live P0 verification up to $d=32$ and exact analytical bounds through $d=65{,}536$:

| Degree $d$ | Grid $(d+1)^4$ | P0 $K$ | P0 Points ($2sK$) | P0 Max Bits | P5 ($2\times 2, k=2$) | Live P0 (Dedup Q / Time / Max Bits / Chk) |
|---:|---:|---:|---:|---:|---:|---|
| 2 | 81 | 49 | 196 | 679 | 1,813 | 31q / 8.34 ms / 82b / 0.57 ms |
| 4 | 625 | 73 | 292 | 1,099 | 2,701 | 94q / 15.87 ms / 376b / 1.71 ms |
| 8 | 6,561 | 97 | 388 | 1,525 | 3,589 | 292q / 35.76 ms / 1,087b / 7.18 ms |
| 16 | 83,521 | 121 | 484 | 1,981 | 4,477 | 364q / 54.89 ms / 1,783b / 14.95 ms |
| 32 | 1,185,921 | 145 | 580 | 2,485 | 5,365 | 433q / 91.58 ms / 2,119b / 37.97 ms |
| 64 | 17,850,625 | 169 | 676 | 3,025 | 6,253 | (analytical) |
| 256 | $4.36 \times 10^{9}$ | 217 | 868 | 3,979 | 8,029 | (analytical) |
| 1,024 | $1.10 \times 10^{12}$ | 265 | 1,060 | 5,089 | 9,805 | (analytical) |
| 65,536 | $1.84 \times 10^{19}$ | 409 | 1,636 | 8,407 | 15,133 | (analytical) |

As $d$ increases by $32{,}768\times$ (from $2$ to $65{,}536$), the full grid explodes from $81$ to $18{,}447{,}869{,}999{,}386{,}460{,}161 \approx 1.84 \times 10^{19}$ points, whereas the P0 hitting set grows logarithmically from $196$ to $1{,}636$ points ($8.3\times$) and its worst-case coordinate bit-length grows from $679$ to $8{,}407$ bits. At $d=32$, live P0 completes in $91.58$ ms ($433$ deduplicated queries, $1{,}460{,}528$ B certificate checked in $37.97$ ms), versus $1{,}185{,}921$ points required by a full grid.

### 8.3 Suite C: Factorized E06 Scaling ($\prod_{j=1}^m (x_j^d + 1)$, $k = 2$)

Suite C evaluates the E06 benchmark family $\prod_{j=1}^m (x_j^d + 1)$ for $d=1$ ($m \in \{2,\dots,20\}$) and $d=4$ ($m \in \{2,\dots,16\}$). Large integer counts from `benchmark_results.json` are properly rounded in scientific notation (e.g., $171{,}714{,}807{,}808 \approx 1.72 \times 10^{11}$; $461{,}168{,}381{,}940{,}415{,}332{,}352 \approx 4.61 \times 10^{20}$). Live P5 Neq finds a counterexample in 1 query on every tested $m$ ($0.26\text{–}1.25$ ms).

#### Panel A: Degree $d = 1$ Factors $\prod_{j=1}^m (x_j + 1)$

| $m$ | Exp. ($2^m$) | Grid $(d+1)^m$ | P0 Points | P5 Theory | P5 Bits | Live P5 Eq (Dedup Q / Time / Cert / Chk) |
|---:|---:|---:|---:|---:|---:|---|
| 2 | 4 | 4 | 904 | 481 | 3 | 25q / 23.05 ms / 970 B / 0.76 ms |
| 4 | 16 | 16 | 190,496 | 3,425 | 4 | 137q / 135.76 ms / 6,250 B / 6.05 ms |
| 6 | 64 | 64 | 18,727,040 | 11,137 | 4 | 301q / 434.98 ms / 17,637 B / 19.26 ms |
| 8 | 256 | 256 | $2.14 \times 10^{9}$ | 25,921 | 5 | 529q / 1,067.40 ms / 38,666 B / 48.73 ms |
| 10 | 1,024 | 1,024 | $1.72 \times 10^{11}$ | 50,081 | 5 | 821q / 1,999.40 ms / 72,935 B / 92.67 ms |
| 12 | 4,096 | 4,096 | $1.32 \times 10^{13}$ | 85,921 | 5 | (analytical) |
| 16 | 65,536 | 65,536 | $9.01 \times 10^{16}$ | 201,857 | 6 | (analytical) |
| 20 | 1,048,576 | 1,048,576 | $4.61 \times 10^{20}$ | 392,161 | 6 | (analytical) |

#### Panel B: Degree $d = 4$ Factors $\prod_{j=1}^m (x_j^4 + 1)$

| $m$ | Exp. ($2^m$) | Grid $(d+1)^m$ | P0 Points | P5 Theory | P5 Bits | Live P5 Eq (Dedup Q / Time / Cert / Chk) |
|---:|---:|---:|---:|---:|---:|---|
| 2 | 4 | 25 | 1,800 | 1,369 | 3 | 25q / 60.82 ms / 1,104 B / 1.42 ms |
| 4 | 16 | 625 | 317,472 | 10,001 | 4 | 137q / 369.61 ms / 7,212 B / 10.91 ms |
| 6 | 64 | 15,625 | 31,211,648 | 32,809 | 4 | 301q / 1,199.37 ms / 21,045 B / 37.69 ms |
| 8 | 256 | 390,625 | $3.21 \times 10^{9}$ | 76,705 | 5 | 529q / 2,708.90 ms / 47,526 B / 86.96 ms |
| 10 | 1,024 | 9,765,625 | $2.58 \times 10^{11}$ | 148,601 | 5 | (analytical) |
| 12 | 4,096 | 244,140,625 | $1.98 \times 10^{13}$ | 255,409 | 5 | (analytical) |
| 16 | 65,536 | $1.53 \times 10^{11}$ | $1.26 \times 10^{17}$ | 601,409 | 6 | (analytical) |

Three scaling crossovers stand out:
1. **P5 vs. P0 Sparse:** At $m=20, d=1$, P0 Sparse requires $461{,}168{,}381{,}940{,}415{,}332{,}352 \approx 4.61 \times 10^{20}$ points, while P5 requires $392{,}161$ theoretical points (over $10^{15}\times$ smaller) and crosses below full symbolic expansion ($2^{20} = 1{,}048{,}576$ terms) as well.
2. **P5 vs. True-Degree Grid:** At $m=16, d=4$, even a tight true-degree grid $(4+1)^{16} = 152{,}587{,}890{,}625 \approx 1.53 \times 10^{11}$ is $2.5 \times 10^5$ times larger than P5's $601{,}409$ theoretical points.
3. **Deduplication and certificate checking speed:** Because $b=1$ yields trivial within-block weight $w_0 = 1$, deduplicating across primes collapses live P5 queries dramatically: at $m=10, d=1$, $50{,}081$ theoretical points deduplicate to $821$ distinct queries ($1.999$ s total; $72{,}935$ B certificate checked in $92.67$ ms, a $21.6\times$ speedup over end-to-end verification). At $m=8, d=4$, $76{,}705$ theoretical points deduplicate to $529$ queries ($2.709$ s total; checked in $86.96$ ms, a $31.2\times$ speedup).

### 8.4 Suite D: Budget Sweep and Zero False-Equivalence Safety (T15d)

Suite D runs the P0 budgeted verifier across all 15 Suite A benchmarks while varying `max_queries` from 1 to 2,000 (`max_primes = 2000`, `max_time_sec = 2.0`) and `max_coord_bits` from 4 to 4,096 (`max_queries = 20000`, `max_primes = 2000`, `max_time_sec = 2.0`). Across all 14 sweep configurations (**210 verifier invocations**), the false `Equivalent` count is identically **0**, empirically corroborating Theorem 5.2(3):

| `max_queries` | Eq | Neq | Unk | Unk % | False Eq | `max_coord_bits` | Eq | Neq | Unk | Unk % | False Eq |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 2 | 13 | 86.7% | **0** | 4 | 2 | 5 | 8 | 53.3% | **0** |
| 5 | 2 | 5 | 8 | 53.3% | **0** | 16 | 2 | 6 | 7 | 46.7% | **0** |
| 10 | 2 | 5 | 8 | 53.3% | **0** | 64 | 4 | 6 | 5 | 33.3% | **0** |
| 25 | 3 | 6 | 6 | 40.0% | **0** | 256 | 4 | 6 | 5 | 33.3% | **0** |
| 50 | 4 | 6 | 5 | 33.3% | **0** | 1,024 | 4 | 6 | 5 | 33.3% | **0** |
| 100 | 4 | 6 | 5 | 33.3% | **0** | 4,096 | 5 | 6 | 4 | 26.7% | **0** |
| 500 | 5 | 6 | 4 | 26.7% | **0** | — | — | — | — | — | — |
| 2,000 | 5 | 6 | 4 | 26.7% | **0** | — | — | — | — | — | — |

---

## 9. Threats to Validity, Limitations, and Future Work

We summarize the principal threats to validity and structural limitations of the current framework:

1. **Program model restrictions:** Our semantics covers loop-free, branch-free arithmetic expressions and SLPs over exact $\mathbb{Q}$ without division, conditionals, side effects, floating-point rounding, or modular integer overflow. Extending to rational functions (division) or piecewise-polynomial programs (branches) requires separate domain-exclusion or path-splitting reductions; extending to floating-point arithmetic breaks polynomial algebra altogether.
2. **Static over-approximation and intermediate bit-growth:** Compositional static analysis (`inferBounds`, `inferBoundsSLP`) ignores algebraic cancellations (e.g., $(x+1)^m$ minus itself has static sparsity $2\cdot 2^m$ despite true sparsity $0$). Furthermore, as noted in Remark 4.3, exact rational evaluation of repeated-squaring DAGs can incur exponential intermediate bit-length; mitigating this in practice requires modular multi-prime arithmetic or Chinese Remaindering, which we leave for future mechanization.
3. **Scope of P5 depth-4 PIT:** Theorems 6.6–6.7 require (a) a *known*, *pairwise disjoint* variable partition into $m$ blocks, (b) an ordered characteristic-$0$ field ($\mathbb{Q}$) for Descartes' Rule of Signs, and (c) constant top fan-in $k = O(1)$ (cardinality scales as $(mks)^{O(k)}$). Handling unknown partitions [AgrawalSahaSaxena2013], overlapping variables [DuttaDwivediSaxena2021], quasi-polynomial dependence $(ndk)^{O(\log n)}$ on $k$ (via black-box ROABP hitting sets [ForbesShpilka2013, GuoGurjar2020]) or white-box polynomial dependence [RazShpilka2005], or finite fields of small characteristic remains open within our formalization.
4. **Non-mechanized components:** Two engineering layers are not yet mechanized in Lean 4: (a) a concrete RAM/Turing step-count theorem for hitting-set generation (T11B currently mechanizes bit-length and abstract `CostModel` bounds), and (b) the P5 structured certificate checker `check_block_eq_certificate` (currently implemented and tested in Python, whereas P4's `checkEq`/`checkNeq` are mechanized in Lean 4).
5. **Empirical benchmark threat to validity:** Wall-clock timings in Section 8 reflect single-machine CPython execution of `fractions.Fraction` and are sensitive to interpreter overhead, whereas query counts, deduplicated point counts, coordinate bit-lengths, and serialized JSON certificate byte sizes are platform-independent structural metrics.

**Future Work.** Natural next steps include: (1) mechanizing `check_block_eq_certificate` and its soundness theorem in Lean 4 to bring P5 certificates into the same minimal TCB as P4; (2) incorporating tighter sparsity/degree static analyses (e.g., per-variable degree vectors rather than a single global $d$, and lightweight algebraic simplification) proved sound against `toMvPoly`; (3) formalizing modular evaluation modulo sufficiently many primes to curb intermediate bit-growth during exact SLP evaluation; and (4) mechanizing black-box ROABP hitting sets [ForbesShpilka2013, GuoGurjar2020] to achieve quasi-polynomial dependence $(ndk)^{O(\log n)}$ on top fan-in $k$ (or white-box polynomial dependence via Raz–Shpilka [RazShpilka2005]) in the low-degree regime.

---

## 10. Conclusion

We have established a complete, machine-checked bridge from arithmetic program semantics to provably complete differential testing and independent proof-carrying certificates:
$$\text{Program Semantics} \;\Longrightarrow\; \text{PIT Reduction} \;\Longrightarrow\; \text{Deterministic Hitting Sets} \;\Longrightarrow\; \text{Verified Differential Testing} \;\Longrightarrow\; \text{Checkable Certificates}.$$
Our zero-dependency Lean 4.36.0 formalization (28 files, 13,575 LOC, 884 theorems, standard axioms only) mechanizes both the full bounded-sparse pipeline (P0–P4 / T01–T16)—including exact bit-length bounds, Chebyshev prime bounds, universal Gaussian-elimination lower bounds, $O(k)$ DAG analysis, budgeted safety, and independent certificate checkers—and a structured depth-4 extension for variable-partitioned sum-of-products programs over $\mathbb{Q}$ (P5 / T17–T20) powered by a purely algebraic proof of Descartes' Rule of Signs and inductive Hamming-ball elimination. Cross-verified empirical benchmarks confirm orders-of-magnitude reductions in query count, coordinate bit-length, and certificate size over full grids and naive sparse expansion, with zero false equivalence verdicts across all budget regimes. The modular separation between semantics, hitting-set completeness, and certificate checking ensures that any future deterministic PIT advance for broader circuit classes can be plugged directly into the verification pipeline.

---

## References

- **[AgrawalGurjarKorwarSaxena2015]** Manindra Agrawal, Rohit Gurjar, Arpita Korwar, and Nitin Saxena. *Hitting-Sets for ROABP and Sum of Set-Multilinear Circuits*. SIAM Journal on Computing, 44(3):669–697, 2015.
- **[AgrawalSahaSaxena2013]** Manindra Agrawal, Chandan Saha, and Nitin Saxena. *Quasi-polynomial Hitting-set for Set-depth-$\Delta$ Formulas*. Proc. STOC 2013, pp. 321–330. ACM, 2013.
- **[AgrawalVinay2008]** Manindra Agrawal and V. Vinay. *Arithmetic Circuits: A Chasm at Depth Four*. Proc. FOCS 2008, pp. 67–75. IEEE, 2008.
- **[BarrettEtAl2026CSLib]** Clark W. Barrett, Swarat Chaudhuri, Fabrizio Montesi, Jim Grundy, Pushmeet Kohli, Leonardo de Moura, Alexandre Rademaker, and Sorrachai Yingchareonthawornchai. *CSLib: The Lean Computer Science Library*. arXiv:2602.04846, 2026.
- **[BenOrTiwari1988]** Michael Ben-Or and Prasoon Tiwari. *A Deterministic Algorithm for Sparse Multivariate Polynomial Interpolation*. Proc. STOC 1988, pp. 301–309. ACM, 1988.
- **[DeMilloLipton1978]** Richard A. DeMillo and Richard J. Lipton. *A Probabilistic Remark on Algebraic Program Testing*. Information Processing Letters, 7(4):193–195, 1978.
- **[DuttaDwivediSaxena2021]** Pranjal Dutta, Prateek Dwivedi, and Nitin Saxena. *Deterministic Identity Testing Paradigms for Bounded Top-Fanin Depth-4 Circuits*. Proc. CCC 2021, LIPIcs 200:11:1–11:27, 2021.
- **[ForbesSaptharishiShpilka2014]** Michael A. Forbes, Ramprasad Saptharishi, and Amir Shpilka. *Hitting Sets for Multilinear Read-Once Algebraic Branching Programs, in Any Order*. Proc. STOC 2014, pp. 867–875. ACM, 2014.
- **[ForbesShpilka2012]** Michael A. Forbes and Amir Shpilka. *On Identity Testing of Tensors, Low-Rank Recovery and Compressed Sensing*. Proc. STOC 2012, pp. 163–172. ACM, 2012.
- **[ForbesShpilka2013]** Michael A. Forbes and Amir Shpilka. *Quasipolynomial-time Identity Testing of Non-Commutative and Read-Once Oblivious Algebraic Branching Programs*. Proc. FOCS 2013, pp. 243–252. IEEE, 2013.
- **[GuoGurjar2020]** Zeyu Guo and Rohit Gurjar. *Improved Explicit Hitting-Sets for ROABPs*. Proc. APPROX/RANDOM 2020, LIPIcs 176:4:1–4:16, 2020.
- **[GurjarKorwarSaxenaThierauf2017]** Rohit Gurjar, Arpita Korwar, Nitin Saxena, and Thomas Thierauf. *Deterministic Identity Testing for Sum of Read-Once Oblivious Arithmetic Branching Programs*. Computational Complexity, 26(4):835–880, 2017.
- **[KabanetsImpagliazzo2004]** Valentine Kabanets and Russell Impagliazzo. *Derandomizing Polynomial Identity Tests Means Proving Circuit Lower Bounds*. Computational Complexity, 13(1–2):1–46, 2004.
- **[KarninShpilka2011]** Zohar S. Karnin and Amir Shpilka. *Black Box Polynomial Identity Testing of Generalized Depth-3 Arithmetic Circuits with Bounded Top Fan-in*. Combinatorica, 31(3):333–364, 2011.
- **[KayalSaxena2007]** Neeraj Kayal and Nitin Saxena. *Polynomial Identity Testing for Depth 3 Circuits*. Computational Complexity, 16(2):115–138, 2007.
- **[KimTan2023]** Sunpill Kim and Yong Kiam Tan. *The Schwartz–Zippel Lemma*. Archive of Formal Proofs, April 2023.
- **[KlivansSpielman2001]** Adam R. Klivans and Daniel A. Spielman. *Randomness Efficient Identity Testing of Multivariate Polynomials*. Proc. STOC 2001, pp. 216–223. ACM, 2001.
- **[Koiran2011]** Pascal Koiran. *Shallow Circuits with High-Powered Inputs*. Proc. ICS 2011, pp. 309–320. Tsinghua University Press, 2011.
- **[Koiran2012]** Pascal Koiran. *Arithmetic Circuits: The Chasm at Depth Four Gets Wider*. Theoretical Computer Science, 448:56–65, 2012.
- **[McKeeman1998]** William M. McKeeman. *Differential Testing for Software*. Digital Technical Journal, 10(1):100–107, 1998.
- **[RazShpilka2005]** Ran Raz and Amir Shpilka. *Deterministic Polynomial Identity Testing in Non-Commutative Models*. Computational Complexity, 14(1):1–19, 2005.
- **[Saxena2008]** Nitin Saxena. *Diagonal Circuit Identity Testing and Lower Bounds*. Proc. ICALP 2008, Part I, LNCS 5125:60–71. Springer, 2008.
- **[Saxena2009]** Nitin Saxena. *Progress on Polynomial Identity Testing*. Bulletin of the EATCS, 99:49–79, 2009.
- **[Schwartz1980]** Jacob T. Schwartz. *Fast Probabilistic Algorithms for Verification of Polynomial Identities*. Journal of the ACM, 27(4):701–717, 1980.
- **[ShpilkaVolkovich2015]** Amir Shpilka and Ilya Volkovich. *Read-Once Polynomial Identity Testing*. Computational Complexity, 24(3):477–532, 2015.
- **[ShpilkaYehudayoff2010]** Amir Shpilka and Amir Yehudayoff. *Arithmetic Circuits: A Survey of Recent Results and Open Questions*. Foundations and Trends in Theoretical Computer Science, 5(3–4):207–388, 2010.
- **[Tavenas2015]** Sébastien Tavenas. *Improved Bounds for Reduction to Depth 4 and Depth 3*. Information and Computation, 240:2–11, 2015.
- **[Zippel1979]** Richard Zippel. *Probabilistic Algorithms for Sparse Polynomials*. Proc. EUROSAM '79, LNCS 72:216–226. Springer, 1979.
