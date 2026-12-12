# T01–T20 任务交付报告（Task Delivery Report）

> **项目**：`VerifiedDifferentialTesting` — 基于多项式恒等测试（PIT）的可证明完备差分测试  
> **工具链**：`leanprover/lean4:v4.36.0`（零外部依赖，仅使用 Lean 4 核心库 `Init` 与 `Std`）  
> **对齐文档**：[`verified_differential_testing_roadmap.md`](../verified_differential_testing_roadmap.md)（第 4–11 节，P0–P5，共 23 项任务编号 `T01`–`T20`，含 `T11B`、`T19a`、`T19b`、`T19c`）  
> **代码规模**：28 个 Lean 4 文件（13,575 行）+ 10 个 Python 参考实现与基准脚本（4,469 行）

---

## 1. 全任务总览表（Master Task Status Table）

下表覆盖研究路线第 9 节全部 23 项任务编号，逐一列出对应的 Lean 4 模块路径、核心定理名称、公理审计状态及最终验收状态。

| 任务 ID | 路线章节 | 命题或任务 | Lean 4 模块路径 | 核心导出定理名称 | 公理审计（`#print axioms`） | 状态 |
|---|---|---|---|---|---|---|
| **T01** | P1.1 | 程序多项式语义一致性（AST 与 SLP） | `VerifiedDifferentialTesting/Semantics/{Syntax,Evaluation,PolynomialSemantics}.lean` | `eval_eq_polynomial_eval`, `evalRootedSLP_eq_polynomial_eval`, `toMvPolyRootedSLP_eq` | 标准公理（`propext`, `Classical.choice`, `Quot.sound`） | **已机械验证** |
| **T02** | P1.2 | 等价性与 PIT 双向规约 | `VerifiedDifferentialTesting/Semantics/Equivalence.lean` | `mvPoly_eq_zero_of_eval_eq_zero_all`, `equiv_iff_polynomial_eq`, `equiv_iff_polynomial_sub_eq_zero`, `slp_equiv_iff_polynomial_sub_eq_zero` | 标准公理（`propext`, `Classical.choice`, `Quot.sound`） | **已机械验证** |
| **T03** | P1.3 | 差分支撑与次数上界 | `VerifiedDifferentialTesting/Algebra/Sparsity.lean` | `diff_sparsity_le`, `diff_degBounded`, `diff_isBoundedSparse`, `program_diff_isBoundedSparse`, `slp_diff_isBoundedSparse` | 标准公理（`propext`, `Classical.choice`, `Quot.sound`） | **已机械验证** |
| **T04** | P2.1 | Kronecker 编码单射与范围 | `VerifiedDifferentialTesting/Algebra/Kronecker.lean` | `kroneckerEncode_lt`, `kroneckerEncode_injective`, `kroneckerEncode_eq_iff`, `kroneckerEncode_lt_two_pow` | 标准公理（`propext`, `Quot.sound`） | **已机械验证** |
| **T05** | P2.2 | 不同素因子数量上界 | `VerifiedDifferentialTesting/Algebra/PrimeSeparation.lean` | `prod_primes_dvd`, `two_pow_le_prod_primes`, `card_prime_divisors_lt`, `card_prime_divisors_le` | 标准公理（`propext`, `Quot.sound`） | **已机械验证** |
| **T06** | P2.2 | 有限素数列表分离定理 | `VerifiedDifferentialTesting/Algebra/PrimeSeparation.lean` | `exists_separating_prime`, `exists_separating_prime_family`, `firstPrimes_all_prime`, `firstPrimes_le_bound` | 标准公理（`propext`, `Classical.choice`, `Quot.sound`） | **已机械验证** |
| **T07** | P2.3 | 变量代换保持非零性 | `VerifiedDifferentialTesting/Algebra/Substitution.lean` | `substExp_mod_eq`, `eval_substPoly`, `substPoly_ne_zero_of_collision_free`, `exists_prime_substPoly_ne_zero`, `substPoly_sparsity_le`, `substPoly_natDegree_le` | 标准公理（`propext`, `Classical.choice`, `Quot.sound`） | **已机械验证** |
| **T08** | P2.4 | 范德蒙德矩阵可逆性 | `VerifiedDifferentialTesting/Algebra/Vandermonde.lean` | `two_pow_injective`, `vandermonde_eq_zero_of_distinct`, `vandermonde_list_eq_zero`, `vandermondeProd_ne_zero` | 标准公理（`propext`, `Classical.choice`, `Quot.sound`） | **已机械验证** |
| **T09** | P2.4 | 一元稀疏 PIT 完备性（含代数笛卡尔符号法则） | `VerifiedDifferentialTesting/HittingSet/Univariate.lean` | `uni_sparse_pit_complete`, `uni_sparse_pit_iff`, `exists_uni_witness`, `card_pos_roots_lt_sparsity`, `exists_simultaneous_pos_nonroot` | 标准公理（`propext`, `Classical.choice`, `Quot.sound`） | **已机械验证** |
| **T10** | P2.5 / P0 | 多元稀疏命中集完备性与根定理 P0 | `VerifiedDifferentialTesting/HittingSet/{Multivariate,Completeness}.lean`, `MainTheorem.lean` | `exists_hittingSet_witness`, `hittingSet_complete`, `differential_testing_complete`, `slp_differential_testing_complete`, `main_differential_testing_complete` | 标准公理（`propext`, `Classical.choice`, `Quot.sound`） | **已机械验证** |
| **T11** | P3.1 | 命中集数量上界 | `VerifiedDifferentialTesting/HittingSet/UpperBound.lean` | `hittingSet_length`, `hittingSet_length_eq`, `hittingSet_length_le_poly`, `hittingSet_length_deg_zero`, `hittingSetDedup_length_le` | 标准公理（`propext`, `Classical.choice`, `Quot.sound`） | **已机械验证** |
| **T11B** | P3.2 | 输入位长与生成复杂度（注 1） | `VerifiedDifferentialTesting/HittingSet/EncodingComplexity.lean`, `Algebra/PrimeSeparation.lean` | `pMax_le_poly`, `coordBitLength_le`, `totalEncodingBits_le`, `totalEncodingBits_le_poly`, `totalVerifyCost_le`, `hittingSet_totalVerifyCost_le` | 标准公理（`propext`, `Classical.choice`, `Quot.sound`） | **已机械验证**（见注 1 边界说明） |
| **T12** | P3.3 | 固定通用测试集数量下界 | `VerifiedDifferentialTesting/Algebra/LinearNullspace.lean`, `HittingSet/LowerBound.lean` | `exists_nonzero_kernel_vec_list`, `exists_vanishing_nonzero_poly`, `exists_indistinguishable_pair_of_lt`, `hitting_set_lower_bound` | 标准公理（`propext`, `Classical.choice`, `Quot.sound`） | **已机械验证** |
| **T13** | P4.1 | 静态分析正确性（AST 与 DAG/SLP） | `VerifiedDifferentialTesting/Verification/StaticAnalysis.lean` | `inferBounds_sound`, `inferBoundsSLP_sound`, `inferBoundsRootedSLP_sound`, `combinedBounds_sound`, `combinedBoundsSLP_sound` | 标准公理（`propext`, `Classical.choice`, `Quot.sound`） | **已机械验证** |
| **T14** | P4.2 | 测试集生成器正确性 | `VerifiedDifferentialTesting/Verification/DifferentialTesting.lean` | `computeWeights_getElem`, `generateHittingSet_eq`, `mem_generateHittingSet_iff`, `generateHittingSetDedup_eq` | 标准公理（`propext`, `Classical.choice`, `Quot.sound`） | **已机械验证** |
| **T15** | P4.2 | 验证器总正确性（T15a–T15d 与 SLP） | `VerifiedDifferentialTesting/Verification/{DifferentialTesting,Correctness}.lean` | `verifyEquivalence_equivalent_sound`, `verifyEquivalence_notEquivalent_sound`, `verifyEquivalence_complete`, `verifyEquivalence_total`, `verifyEquivalenceBudgeted_equivalent_sound`, `verifyEquivalenceSLP_total` | 标准公理（`propext`, `Classical.choice`, `Quot.sound`） | **已机械验证** |
| **T16** | P4.3 | 证书检查器正确性 | `VerifiedDifferentialTesting/Verification/Certificate.lean` | `checkEq_sound`, `checkNeq_sound`, `produceEqCertificate_valid`, `produceNeqCertificate_valid`, `produceEqCertificate_of_equiv`, `produceNeqCertificate_of_not_equiv` | 标准公理（`propext`, `Classical.choice`, `Quot.sound`） | **已机械验证** |
| **T17** | P5.1 | 乘积结构非零性及组合测试 | `VerifiedDifferentialTesting/OpenProblems/ProductStructure.lean` | `mvPolyProd_eq_zero_iff`, `mvPolyProd_ne_zero_iff`, `prodHittingSet_complete`, `prodHittingSet_length` | 标准公理（`propext`, `Classical.choice`, `Quot.sound`） | **已机械验证** |
| **T18** | P5.2 | 特定结构下的加法抵消分析 | `VerifiedDifferentialTesting/OpenProblems/Cancellation.lean` | `hammingBall_length_le`, `sumProdMvPolyWeighted_eq_zero_of_hammingBall`, `sumProdMvPoly_eq_zero_of_hammingBall_all_u`, `two_product_cancellation_proportional` | 标准公理（`propext`, `Classical.choice`, `Quot.sound`） | **已机械验证** |
| **T19a** | P5.3 | 结构保持变量代换 | `VerifiedDifferentialTesting/OpenProblems/StructuredHittingSet.lean` | `eval_sumProdMvPoly_blockSubst`, `blockSubst_ne_zero_of_collision_free`, `exists_prime_blockSubst_ne_zero` | 标准公理（`propext`, `Classical.choice`, `Quot.sound`） | **已机械验证** |
| **T19b** | P5.4 | 结构化通用命中集 | `VerifiedDifferentialTesting/OpenProblems/StructuredHittingSet.lean` | `structuredHittingSet`, `structuredHittingSet_complete` | 标准公理（`propext`, `Classical.choice`, `Quot.sound`） | **已机械验证** |
| **T19c** | P5.5 | 结构化命中集复杂度界 | `VerifiedDifferentialTesting/OpenProblems/StructuredHittingSet.lean` | `structuredHittingSet_length_le`, `structuredHittingSet_coord_bound`, `structuredHittingSet_bitWidth_bound`, `structuredHittingSet_length_le_two` | 标准公理（`propext`, `Classical.choice`, `Quot.sound`） | **已机械验证** |
| **T20** | P5.6 | 扩展程序类别的等价性定理（注 2） | `VerifiedDifferentialTesting/OpenProblems/StructuredHittingSet.lean`, `MainTheorem.lean` | `block_differential_testing_complete`, `factorized_differential_testing_complete`, `main_structured_depth4_complete` | 标准公理（`propext`, `Classical.choice`, `Quot.sound`） | **已机械验证**（见注 2 边界说明） |

**重要范围边界说明（严格对应科学诚实性原则）**：
- **注 1（T11B 边界）**：Lean 4 已机械验证的内容包括：测试集精确基数与多项式上界（`hittingSet_length_le_poly`）、初等切比雪夫式最大素数上界 $p_{\max} \le 8 K (\operatorname{bitWidth}(K) + 1)$（`firstPrimes_le_bound` / `pMax_le_poly`）、单坐标及总编码位长的显式多项式上界（`coordBitLength_le`、`totalEncodingBits_le_poly`），以及将分析/生成/求值/比较成本严格分离的抽象成本模型 `CostModel` 与不等式（`totalVerifyCost_le`、`hittingSet_totalVerifyCost_le`）。**未**在 Lean 内核中对具体图灵机/RAM 步数级生成复杂度进行形式化；同时明确标注：任意包含重复平方的 SLP 在精确有理数求值时中间位长仍可能呈指数增长，因此不宣称关于紧凑 SLP 规模的无条件多项式位时间验证算法。
- **注 2（T20 与 P5 边界）**：P5（T17–T20）严格限定于**已知、两两不相交变量分块**的深度四程序 $\sum_{i=1}^k \prod_{j=1}^m f_{ij}(x^{(j)})$（定义于有序零特征域 $\mathbb{Q}$），其命中集规模对常数顶层扇入 $k = O(1)$ 为 $\operatorname{poly}(m, b, s, \log(d+1))$，而对 $k$ 呈 $(m k s)^{O(k)}$ 指数依赖；**不涵盖**未知分块、跨块变量重叠或有限域情形。此外，Lean 4 机械验证了 P5 扩展等价性定理（`block_differential_testing_complete`、`factorized_differential_testing_complete`、`main_structured_depth4_complete`），而 P5 的可执行证书检查器（`check_block_eq_certificate`）实现并回归测试于 Python 参考实现中（P4 的独立证书检查器 `checkEq` / `checkNeq` 则已在 Lean 4 中完整机械验证）。
- **注 3（L0 非宣称与精确语义边界）**：P0–P4 将已知稀疏 PIT 技术（Klivans–Spielman 素数模压缩与 Vandermonde / Ben-Or–Tiwari 一元测试）端到端机械化为零依赖 Lean 4 差分测试与证书验证框架，**不宣称**对一般算术电路 PIT 去随机化问题（路线 L0）取得进展。全部语义等价定理均严格针对精确有理数域 $\mathbb{Q}$（Lean `Rat`）上的无循环、无分支、无除法算术程序，不直接适用于存在舍入误差的 IEEE-754 浮点数或存在模溢出的定宽机器整数；同时，基准中的随机差分测试仅具**反驳可靠性**，通过随机测试永不构成等价证明。

---

## 2. 统一完成标准检查清单（Roadmap Section 9.2 Definition of Done）

以下逐项核对 [`verified_differential_testing_roadmap.md`](../verified_differential_testing_roadmap.md) 第 9.2 节的 6 条完成标准，并附上可复现的实测证据：

- [x] **固定 Lean 版本并记录依赖**  
  - `lean-toolchain` 固定为 `leanprover/lean4:v4.36.0`。  
  - `lakefile.toml` 开启 `autoImplicit = false` 与 `relaxedAutoImplicit = false`，防止隐式变量引入潜在定理陈述偏差。  
  - `lake-manifest.json` 记录 `"packages": []`：本项目为**零外部依赖**纯 Lean 4 形式化（不依赖 Mathlib，所有核心代数、多项式环、初等数论、线性代数与笛卡尔符号法则均在仓库内独立构造并验证）。
- [x] **定理的量词、假设与输出精确对应研究路线数学命题**  
  - 根定理 P0（`main_differential_testing_complete` 与 `main_slp_differential_testing_complete`）、复杂度上界与下界（`main_hittingSet_bounds`、`totalEncodingBits_le_poly`）、端到端验证器与证书检查器（`main_end_to_end_verifier`）及 P5 结构化深度四等价性定理（`main_structured_depth4_complete`）的签名与量词均在独立交叉审计中逐条核对。  
  - T11B 与 T20 的实现范围边界在本文第 1 节与第 3 节中均作显式区分。
- [x] **`lake build` 成功，无 `sorry`、`admit`、自定义 `axiom` 或 `native_decide`，公理依赖仅含标准基础公理**  
  - 运行 `lake build VerifiedDifferentialTesting Tests`：`Build completed successfully (59 jobs).`，0 errors，0 warnings。  
  - 全仓库 28 个 `.lean` 文件代码级扫描确认：0 处 `sorry`、0 处 `admit`、0 处自定义 `axiom`、0 处 `native_decide`（仅模块注释文本中说明“zero `sorry`, zero `axiom`, zero `native_decide`”）。  
  - 对 42 个核心定理与顶层导出定理执行 `#print axioms`，全部仅依赖标准基础公理子集：`[propext, Quot.sound]` 或 `[propext, Classical.choice, Quot.sound]`。
- [x] **依赖任务已通过验证，证明可重复构建**  
  - 全链路按 M1（T01–T03）→ M2（T04–T10）→ M3（T11/T11B/T12）→ M4–M5（T13–T16）→ M6–M7（T17–T20）构建并通过 `MainTheorem.lean` 与根模块 `VerifiedDifferentialTesting.lean` 统一汇总编译。
- [x] **包含正例、反例及边界测试**  
  - Lean 4 内核验证测试集：`tests/Tests/Examples.lean`（472 行，完整覆盖路线 11.1 节全部最小验证样例 `E01`–`E08`）与 `tests/Tests/Regression.lean`（340 行，覆盖 `n = 0`、`n = 1`、`d = 0`、零多项式、重复平方 SLP、共享 DAG、预算耗尽与 T12 具体下界实例化）。  
  - Python 精确有理数测试套件：`pytest experiments/tests/test_vdt.py -v` 实测 **22 passed in 0.43s**（含 E01–E08、P5 多变量分块、对角线消失反例、`k=3` 抵消、重复平方 SLP 及 4 项证书检查器加固回归测试）。
- [x] **清楚区分数学证明、可执行实现、复杂度分析和经验结果**  
  - 数学定理、可执行 Lean/Python 实现、抽象/具体复杂度界限与经验基准数据（`experiments/results/benchmark_results.json` 与 `experiments/results/summary.md`）分层记录；明确标注随机差分测试仅具**反驳可靠性**（`NoCounterexampleFound` 永不蕴含等价性）。  
  - 两轮独立交叉审计（Lean 形式化审计 + Python 参考实现与基准审计）已完成并全部闭环（详见第 4 节）。

---

## 3. T01–T20 逐任务交付详情（按路线 9.1 节八字段模板）

以下严格按照 [`verified_differential_testing_roadmap.md`](../verified_differential_testing_roadmap.md) 第 9.1 节模板给出全部 23 项任务编号的完整交付记录。

---

### T01: 程序多项式语义一致性（P1.1）
- **数学命题**：对任意有限算术表达式 $P \in \mathrm{Program}(n)$ 及任意带输出寄存器的直线程序 $S \in \mathrm{RootedSLP}(n)$，存在规范稀疏形式多项式 $f_P, f_S \in \mathbb{Q}[x_1,\ldots,x_n]$，使得对所有 $x \in \mathbb{Q}^n$ 均有 $\operatorname{eval}(P, x) = f_P(x)$、$\operatorname{evalRootedSLP}(S, x) = f_S(x)$，且直接编译 SLP 与展开为 AST 后编译得到完全相同的规范多项式 $f_S = f_{S.\mathrm{toProgram}}$。
- **前置假设**：有限无环算术程序（仅含常量 $c \in \mathbb{Q}$、变量 $x_i$、加、减、乘；无分支、无循环、无除法），采用精确有理数语义 `Rat`。
- **依赖任务**：无（使用 `Algebra/PolyCore.lean` 的规范稀疏多项式环 `MvPoly n`）。
- **证明**：
  - 手工思路：对 `Program n` 语法树作结构归纳，以及对 `SLP n k` 的指令后缀构造（`nil` / `snoc`）作归纳，利用多项式求值同态性质（`eval_const`、`eval_var`、`eval_add`、`eval_sub`、`eval_mul`）验证求值一致。
  - Lean 形式化路径：`Semantics/Syntax.lean` 定义 `Program n`、`SLPInstr n k`、`SLP n m`、`RootedSLP n` 及展开函数 `toProgram`；`Semantics/Evaluation.lean` 定义 `eval`、`evalSLP`、`evalRootedSLP` 并证 `evalSLP_eq_eval_toProgram` 与 `evalRootedSLP_eq_eval_toProgram`；`Semantics/PolynomialSemantics.lean` 定义 `toMvPoly`、`toMvPolySLP`、`toMvPolyRootedSLP` 并证明一致定理。
- **反例/边界测试**：覆盖 `n = 0`（无变量常量程序）、`n = 1`、零多项式（`x - x`、`0 * x`）、重复平方 SLP（`repSquareSLP`）与共享 DAG（`sharedQuadSLP1`、`sharedSumDoubleSLP`），见 `tests/Tests/Examples.lean` 与 `tests/Tests/Regression.lean`；Python 测试 `test_eval_matches_symbolic_expansion_ast_slp_and_block` 验证 AST/SLP/Block 三类程序与符号展开完全一致。
- **验收**：`lake build VerifiedDifferentialTesting Tests` 通过；0 `sorry`/自定义公理；`#print axioms` 仅含 `[propext, Classical.choice, Quot.sound]`。
- **输出接口**：`VerifiedDifferentialTesting.Semantics.eval_eq_polynomial_eval`、`VerifiedDifferentialTesting.Semantics.evalSLP_eq_polynomial_eval`、`VerifiedDifferentialTesting.Semantics.evalRootedSLP_eq_polynomial_eval`、`VerifiedDifferentialTesting.Semantics.toMvPolyRootedSLP_eq`。
- **状态**：已机械验证。

---

### T02: 等价性与 PIT 双向规约（P1.2）
- **数学命题**：定义语义等价 $P \equiv Q \iff \forall x \in \mathbb{Q}^n,\ \operatorname{eval}(P, x) = \operatorname{eval}(Q, x)$（SLP 同理），证明对任意 $P, Q \in \mathrm{Program}(n)$ 与 $S_1, S_2 \in \mathrm{RootedSLP}(n)$：
  $$P \equiv Q \iff \operatorname{toMvPoly}(P) = \operatorname{toMvPoly}(Q) \iff \operatorname{toMvPoly}(P) - \operatorname{toMvPoly}(Q) = 0,$$
  $$S_1 \equiv_{\mathrm{SLP}} S_2 \iff \operatorname{toMvPolyRootedSLP}(S_1) - \operatorname{toMvPolyRootedSLP}(S_2) = 0.$$
- **前置假设**：系数域为无限域 $\mathbb{Q}$（Lean `Rat`）；程序属于 `Program n` 或 `RootedSLP n`。
- **依赖任务**：T01（`eval_eq_polynomial_eval`、`evalRootedSLP_eq_polynomial_eval`）及 `PolyCore.lean` 的一元无限域消失引理 `UniPoly.eq_zero_of_eval_eq_zero_all`。
- **证明**：
  - 手工思路：反方向由多项式语义一致性直接推出。正方向对变量数 $n$ 归纳：当 $n = 0$ 时唯一单项式为常数项；当 $n \to n+1$ 时将 $f(x_0, y)$ 按首变量 $x_0$ 切片为 $f(x_0, y) = \sum_e (\mathrm{sliceHead}\ f\ e)(y) x_0^e$。固定任意 $y \in \mathbb{Q}^n$，所得一元多项式在全部 $t \in \mathbb{Q}$ 上恒为零，故每个系数 $(\mathrm{sliceHead}\ f\ e)(y) = 0$；再由归纳假设得每个切片多项式恒零，从而 $f = 0$。
  - Lean 形式化路径：`Semantics/Equivalence.lean` 实现 `partialEvalTail` 与 `sliceHead`，证明 `mvPoly_eq_zero_of_eval_eq_zero_all`，进而导出 `mvPoly_eq_iff_eval_eq_all` 与 AST/SLP 双向规约定理。
- **反例/边界测试**：`E01`（等价）、`E02`（不等价）、`E03`（$x - x \equiv 0$）、`E05`（$x_0 - x_1$ 在 $(1,1)$ 相等但形式差多项式非零）及 `n = 0` 回归 `reg_n0_equiv` / `reg_n0_not_equiv`。
- **验收**：双向蕴含完整形式化，明确区分函数逐点相等（`ProgramEquivalent`）与规范形式多项式相等（`toMvPoly P = toMvPoly Q`）；`#print axioms` 仅含标准公理。
- **输出接口**：`VerifiedDifferentialTesting.Semantics.mvPoly_eq_zero_of_eval_eq_zero_all`、`VerifiedDifferentialTesting.Semantics.equiv_iff_polynomial_eq`、`VerifiedDifferentialTesting.Semantics.equiv_iff_polynomial_sub_eq_zero`、`VerifiedDifferentialTesting.Semantics.slp_equiv_iff_polynomial_eq`、`VerifiedDifferentialTesting.Semantics.slp_equiv_iff_polynomial_sub_eq_zero`。
- **状态**：已机械验证。

---

### T03: 差分支撑与次数上界（P1.3）
- **数学命题**：若 $f, g \in \mathbb{Q}[x_1,\ldots,x_n]$（或程序 $P, Q$ / SLP $S_1, S_2$）均满足单变量次数上界 $d$（支撑中每个单项式各分量指数 $\le d$）与稀疏度上界 $s$，则差分多项式 $D = f - g$ 满足 $\operatorname{degBounded}(D, d)$ 且 $\operatorname{sparsity}(D) \le 2s$，即 $(f - g).\mathrm{IsBoundedSparse}\ d\ (2s)$。
- **前置假设**：$n, d, s \in \mathbb{N}$；使用基于支撑集元素全称量化的次数定义 `MvPoly.degBounded`，自然兼容零多项式。
- **依赖任务**：T01（`toMvPoly`、`toMvPolyRootedSLP`）及 `PolyCore.lean` 的支撑/稀疏度性质 `MvPoly.sparsity_sub_le`、`MvPoly.degBounded_sub`。
- **证明**：
  - 手工思路：$\operatorname{supp}(f - g) \subseteq \operatorname{supp}(f) \cup \operatorname{supp}(g)$，系数抵消只会减少非零项数，故 $|{\operatorname{supp}(f-g)}| \le |{\operatorname{supp}(f)}| + |{\operatorname{supp}(g)}| \le 2s$，且任意支撑单项式的各分量指数仍 $\le d$。
  - Lean 形式化路径：`Algebra/Sparsity.lean` 定义 `MvPoly.IsBoundedSparse`、`Algebra.IsBoundedSparse`、`Algebra.IsBoundedSparseSLP`，证明零多项式闭合（`IsBoundedSparse_zero`）、参数单调性（`IsBoundedSparse.mono`）及差分闭合定理。
- **反例/边界测试**：覆盖零多项式（`E03` 与 `reg_zero_poly_1_equiv` / `reg_zero_poly_2_equiv`）、完全抵消（`SLP_dag_cancel_eq`，真实稀疏度 0）及 $d = 0$（`E04`）。
- **验收**：编译与公理审计通过，覆盖零多项式与 AST/SLP 两类程序。
- **输出接口**：`VerifiedDifferentialTesting.MvPoly.IsBoundedSparse`、`VerifiedDifferentialTesting.Algebra.IsBoundedSparse`、`VerifiedDifferentialTesting.Algebra.IsBoundedSparseSLP`、`VerifiedDifferentialTesting.Algebra.diff_sparsity_le`、`VerifiedDifferentialTesting.Algebra.diff_degBounded`、`VerifiedDifferentialTesting.Algebra.diff_isBoundedSparse`、`VerifiedDifferentialTesting.Algebra.program_diff_isBoundedSparse`、`VerifiedDifferentialTesting.Algebra.slp_diff_isBoundedSparse`。
- **状态**：已机械验证。

---

### T04: Kronecker 编码单射与范围（P2.1）
- **数学命题**：对任意 $n, d \in \mathbb{N}$，定义基 $B = d + 1$ 的 Kronecker 编码 $E(a) = \sum_{i=0}^{n-1} a_i (d+1)^i$。对任意 $a, b : \mathrm{Fin}\ n \to \mathbb{N}$ 满足 $\forall i,\ a_i \le d$ 与 $\forall i,\ b_i \le d$，有：
  1. $0 \le E(a) < (d + 1)^n \le 2^{n \cdot \operatorname{bitWidth}(d)}$；
  2. $E(a) = E(b) \iff a = b$；
  3. 模同余性质 $E(a) \bmod p = \left(\sum_{i=0}^{n-1} a_i ((d+1)^i \bmod p)\right) \bmod p$。
- **前置假设**：$n, d, p \in \mathbb{N}$，指数向量各分量满足 $a_i \le d$；兼容 $d = 0$ 与 $n = 0$。
- **依赖任务**：无。
- **证明**：
  - 手工思路：利用 Horner 递推 $E(a_0, a') = a_0 + (d+1) E(a')$ 对 $n$ 归纳；由 $a_0 < d + 1$ 通过带余除法（`% (d + 1)` 与 `/ (d + 1)`）唯一还原首分量与尾编码；同时递归定义精确位宽 `bitWidth d` $= \lceil \log_2(d + 1)\rceil$ 并证 $d + 1 \le 2^{\operatorname{bitWidth}(d)}$ 与紧性界 $2^{\operatorname{bitWidth}(d)-1} < d + 1$（$d \ge 1$）。
  - Lean 形式化路径：`Algebra/Kronecker.lean` 定义 `natFinSum`、`kroneckerEncode` 与 `bitWidth`，证明范围界、单射性、模同余及位宽性质。
- **反例/边界测试**：$d = 0$（`bitWidth 0 = 0`，编码恒为 0 且唯一向量全 0）、$n = 0$（编码恒为 0）；Python 单元测试 `test_ceil_log2_succ_exact` 逐一核对 $d \in [0, 65536]$ 的位宽公式。
- **验收**：纯构造性证明，公理审计仅含 `[propext, Quot.sound]`（甚至未用到 `Classical.choice`）。
- **输出接口**：`VerifiedDifferentialTesting.Algebra.kroneckerEncode`、`VerifiedDifferentialTesting.Algebra.kroneckerEncode_lt`、`VerifiedDifferentialTesting.Algebra.kroneckerEncode_injective`、`VerifiedDifferentialTesting.Algebra.kroneckerEncode_eq_iff`、`VerifiedDifferentialTesting.Algebra.kroneckerEncode_mod_eq`、`VerifiedDifferentialTesting.Algebra.bitWidth`、`VerifiedDifferentialTesting.Algebra.kroneckerEncode_lt_two_pow`。
- **状态**：已机械验证。

---

### T05: 不同素因子数量上界（P2.2）
- **数学命题**：对任意正整数 $M \ge 1$ 与任意由两两不同素数构成的列表 $ps$，若每个 $p \in ps$ 均整除 $M$，则 $\prod_{p \in ps} p \mid M$ 且 $2^{|ps|} \le \prod_{p \in ps} p \le M$。由此若 $M < 2^k$ 则 $|ps| < k$；若 $M \le 2^k$ 则 $|ps| \le k$。
- **前置假设**：$M \ge 1$，$k \in \mathbb{N}$，$ps$ 无重复且元素均为素数（`IsPrime`）。
- **依赖任务**：无。
- **证明**：
  - 手工思路：先证欧几里得引理（`IsPrime.dvd_mul`），进而对无重复素数表作归纳，由互素性推出所有素因子之积整除 $M$；又因每个素数 $\ge 2$，得 $2^{|ps|} \le \prod_{p \in ps} p \le M$，从而对 $M < 2^k$（或 $M \le 2^k$）直接导出长度上界。
  - Lean 形式化路径：`Algebra/PrimeSeparation.lean` 定义 `IsPrime`、可计算 $O(\sqrt{p})$ 素性判定 `isPrimeBool`（及 `isPrimeBool_iff`）、欧几里得素数无穷定理 `exists_infinite_primes`，并证明 `prod_primes_dvd`、`two_pow_le_prod_primes`、`card_prime_divisors_lt`、`card_prime_divisors_le`。
- **反例/边界测试**：$M = 1$（空积，素因子个数 0）、$M = 2^k$（恰含 1 个素因子 $2 \le k$）；在 `Examples.lean` 中对小素数前缀 `[2]` 与 `[2, 3, 5, 7, 11, 13, 17]` 作直接内核验证。
- **验收**：`card_prime_divisors_le` 公理审计仅含 `[propext, Quot.sound]`，0 `sorry`。
- **输出接口**：`VerifiedDifferentialTesting.Algebra.IsPrime`、`VerifiedDifferentialTesting.Algebra.isPrimeBool_iff`、`VerifiedDifferentialTesting.Algebra.prod_primes_dvd`、`VerifiedDifferentialTesting.Algebra.two_pow_le_prod_primes`、`VerifiedDifferentialTesting.Algebra.card_prime_divisors_lt`、`VerifiedDifferentialTesting.Algebra.card_prime_divisors_le`。
- **状态**：已机械验证。

---

### T06: 有限素数列表分离定理（P2.2）
- **数学命题**：令 $L(n, d) = n \cdot \operatorname{bitWidth}(d)$，$K = \binom{r}{2} L(n, d) + 1$。对任意至多 $r$ 个指数向量组成的列表 $A \subseteq \{0,\ldots,d\}^n$，前 $K$ 个素数列表 `firstPrimes K`（完全不依赖未知支撑 $A$）中至少存在一个素数 $p$，使得对任意不同的 $a, b \in A$ 均有 $E(a) \bmod p \ne E(b) \bmod p$。进一步对由至多 $m$ 个列表构成的族 `As`（每个长度 $\le r$），存在单个素数 $p \in \mathrm{firstPrimes}(m \binom{r}{2} L(n, d) + 1)$ 同时分离所有列表内部的不同对。此外，前 $K$ 个素数满足初等上界 $\forall p \in \mathrm{firstPrimes}(K),\ p \le 8 K (\operatorname{bitWidth}(K) + 1)$。
- **前置假设**：$n, d, r, m \in \mathbb{N}$，向量各分量 $\le d$。
- **依赖任务**：T04（`kroneckerEncode_injective`、`kroneckerEncode_lt_two_pow`）、T05（`card_prime_divisors_le`）。
- **证明**：
  - 手工思路：构造所有无序不同对的非零距离乘积 $M = \prod_{\{a,b\}} |E(a) - E(b)|$。由 T04，每个因子满足 $1 \le |E(a) - E(b)| < 2^{L(n,d)}$，因子总数至多 $\binom{r}{2}$（族情形为 $m \binom{r}{2}$），故 $1 \le M \le 2^{\binom{r}{2} L(n,d)}$。由 T05，前 $K$ 个素数不可能全部整除 $M$，取不整除 $M$ 的 $p$ 即实现模 $p$ 无碰撞。同时在同文件内通过初等切比雪夫型中心二项式系数估计（零 Mathlib 依赖）证明 `firstPrimes_le_bound`。
  - Lean 形式化路径：`Algebra/PrimeSeparation.lean` 实现 `nextPrime`、`firstPrimes`、`pairDists`、`exists_prime_not_dvd_of_le`、`exists_separating_prime_family`、`exists_separating_prime` 及 `firstPrimes_le_bound`。
- **反例/边界测试**：$r \le 1$ 或 $d = 0$ 时 $K = 1$，`firstPrimes 1 = [2]` 退化情形成立；Python 单元测试 `test_first_primes_and_sparse_params_match_generator` 验证 `first_primes` 与参数公式一致。
- **验收**：素数列表仅依赖公开参数 $(n, d, r)$（或 $(m, n, d, r)$），完全不访问未知支撑；公理审计通过。
- **输出接口**：`VerifiedDifferentialTesting.Algebra.firstPrimes`、`VerifiedDifferentialTesting.Algebra.primeCount`、`VerifiedDifferentialTesting.Algebra.familyPrimeCount`、`VerifiedDifferentialTesting.Algebra.firstPrimes_length`、`VerifiedDifferentialTesting.Algebra.firstPrimes_all_prime`、`VerifiedDifferentialTesting.Algebra.firstPrimes_le_bound`、`VerifiedDifferentialTesting.Algebra.exists_separating_prime`、`VerifiedDifferentialTesting.Algebra.exists_separating_prime_family`。
- **状态**：已机械验证。

---

### T07: 变量代换保持非零性（P2.3）
- **数学命题**：定义模权重 $w_i(p) = (d+1)^i \bmod p$、代换曲线点 $\mathrm{substPoint}(n, d, p, t)_i = t^{w_i(p)}$ 及一元代换多项式 $g_p(t) = \mathrm{substPoly}(d, p, D) = D(t^{w_0(p)},\ldots,t^{w_{n-1}(p)})$。证明：
  1. 指数模同余：$\mathrm{substExp}(d, p, m) \bmod p = E(m) \bmod p$；
  2. 求值一致：$g_p(t) = D(\mathrm{substPoint}(n, d, p, t))$；
  3. 若 $D \ne 0$ 且 $p$ 在 $\operatorname{supp}(D)$ 上无碰撞，则 $g_p \ne 0$；结合 T06，对任意非零 $(d, r)$-有界稀疏 $D$，存在 $p \in \mathrm{firstPrimes}(\mathrm{primeCount}(n, d, r))$ 使 $g_p \ne 0$；
  4. $\operatorname{sparsity}(g_p) \le \operatorname{sparsity}(D)$，且当 $p \ge 1$ 时支撑指数与次数均 $\le n d (p - 1)$。
- **前置假设**：$D : \mathrm{MvPoly}\ n$，$d, p, r \in \mathbb{N}$；指数上界需 $p \ge 1$。
- **依赖任务**：T04（`kroneckerEncode_mod_eq`）、T06（`exists_separating_prime`）。
- **证明**：
  - 手工思路：由模运算同余性知无碰撞素数保证支撑中任意两不同单项式的代换指数亦两两不同，因此代换后不存在跨单项式系数抵消，原非零系数原样保留；稀疏度上界与次数上界由项数不增与 $w_i(p) \le p - 1$ 推出。
  - Lean 形式化路径：`Algebra/Substitution.lean` 定义 `weight`、`substExp`、`substPoint`、`substPoly`，依次证明 `substExp_mod_eq`、`eval_substPoly`、`substExp_inj_of_collision_free`、`coeff_substPoly_of_collision_free`、`substPoly_ne_zero_of_collision_free`、`exists_prime_substPoly_ne_zero`、`substPoly_sparsity_le`、`substPoly_support_le`、`substPoly_natDegree_le`。
- **反例/边界测试**：反例（非分离素数可导致碰撞抵消，如 $x_0^2 - x_1$ 在 $d=2, p=2$ 下 $(d+1)^0 \bmod 2 = 1, (d+1)^1 \bmod 2 = 1$）；边界 $d = 0$ 时所有权重为 $1 \bmod p$ 且指数上界为 $0$。
- **验收**：模同余、无碰撞保非零性、稀疏度与次数上界全部机械验证并通过公理审计。
- **输出接口**：`VerifiedDifferentialTesting.Algebra.weight`、`VerifiedDifferentialTesting.Algebra.substPoint`、`VerifiedDifferentialTesting.Algebra.substPoly`、`VerifiedDifferentialTesting.Algebra.substExp_mod_eq`、`VerifiedDifferentialTesting.Algebra.eval_substPoly`、`VerifiedDifferentialTesting.Algebra.substPoly_ne_zero_of_collision_free`、`VerifiedDifferentialTesting.Algebra.exists_prime_substPoly_ne_zero`、`VerifiedDifferentialTesting.Algebra.substPoly_sparsity_le`、`VerifiedDifferentialTesting.Algebra.substPoly_natDegree_le`。
- **状态**：已机械验证。

---

### T08: 范德蒙德矩阵可逆性（P2.4）
- **数学命题**：
  1. 映射 $e \mapsto 2^e$ 在 $\mathbb{N} \to \mathbb{Q}$ 上严格单调且单射，故两两不同指数产生两两不同底数 $z_i = 2^{e_i}$；
  2. 显式范德蒙德行列式乘积 $\prod_{0 \le i < k < r}(z_k - z_i) \ne 0$；
  3. 若 $z_0,\ldots,z_{r-1} \in \mathbb{Q}$ 两两不同且 $\sum_{i=0}^{r-1} c_i z_i^j = 0$ 对所有 $0 \le j < r$ 成立，则 $c_0 = \cdots = c_{r-1} = 0$（列表版适用于任意无重复指数表及扩充测试点个数 $m \ge r$）。
- **前置假设**：域为 $\mathbb{Q}$（`Rat`），底数两两不同（或指数无重复）。
- **依赖任务**：无。
- **证明**：
  - 手工思路：对 $r$ 归纳。当 $r \to r+1$ 时，对每个 $0 \le j < r$ 作行消元 $\mathrm{eq}_{j+1} - z_r \cdot \mathrm{eq}_j$，得到关于 $c'_i = c_i (z_i - z_r)$ 的 $r \times r$ 范德蒙德齐次方程组；由归纳假设得 $c'_i = 0$，又 $z_i \ne z_r$ 故 $c_i = 0$（$i < r$），代回 $j = 0$ 方程得 $c_r = 0$。
  - Lean 形式化路径：`Algebra/Vandermonde.lean` 定义 `finSum`、`finProd`、`vandermondeProd`，证 `two_pow_strictMono`、`two_pow_injective`、`vandermonde_eq_zero_of_distinct`、`vandermonde_list_eq_zero`、`vandermonde_list_eq_zero_of_le`、`vandermondeProd_ne_zero`。
- **反例/边界测试**：$r = 0$（空和，真空成立）；反例：若两底数相等（$z_0 = z_1$）则 $c = (1, -1)$ 构成非零核向量，说明 `hdist` 不可或缺。
- **验收**：零外部依赖直接形式化完成；公理审计仅含标准公理。
- **输出接口**：`VerifiedDifferentialTesting.Algebra.two_pow_injective`、`VerifiedDifferentialTesting.Algebra.vandermonde_eq_zero_of_distinct`、`VerifiedDifferentialTesting.Algebra.vandermonde_list_eq_zero`、`VerifiedDifferentialTesting.Algebra.vandermonde_list_eq_zero_of_le`、`VerifiedDifferentialTesting.Algebra.vandermondeProd_ne_zero`、`VerifiedDifferentialTesting.Algebra.vandermondeProd_two_pow_ne_zero`。
- **状态**：已机械验证。

---

### T09: 一元稀疏 PIT 完备性（P2.4）
- **数学命题**：
  1. **Vandermonde 一元稀疏 PIT**：令 $T_m = \{2^j : 0 \le j < m\}$。对任意稀疏度 $\le m$ 的一元多项式 $g \in \mathbb{Q}[t]$，有 $g = 0 \iff \forall t \in T_m,\ g(t) = 0$；特别地若 $g \ne 0$ 则存在 $j < m$ 使 $g(2^j) \ne 0$。
  2. **纯代数笛卡尔符号法则与正整数同时非根引理（支撑 P5）**：对任意非零一元多项式 $p \in \mathbb{Q}[t]$，其在 $\mathbb{Q}_{>0}$ 中互异正根个数不超过系数符号变化数 $\operatorname{signVariations}(p) \le \operatorname{sparsity}(p) - 1$；由此对任意非零 $s$-稀疏一元多项式列表 $ps$，在 $\{1, 2, \ldots, |ps|(s-1)+1\}$ 中存在单个正整数 $u$ 同时不是其中任何多项式的根。
- **前置假设**：$g \in \mathrm{UniPoly}$（域 $\mathbb{Q}$），$m, s \in \mathbb{N}$。
- **依赖任务**：T08（`vandermonde_list_eq_zero_of_le`）及 `PolyCore.lean` 的线性因式分解 `UniPoly.divByLinear`。
- **证明**：
  - 手工思路：前半部分将 $g(2^j) = \sum c_i (2^{e_i})^j = 0$ 直接归约为 T08（包括从真实项数 $r$ 扩充到上界 $m \ge r$）。后半部分基于 Laguerre/Gauss/Wang 初等代数引理：对任意非零 $q$ 与正数 $r > 0$，乘以 $(t - r)$ 至少使符号变化数严格加 1（完全不使用实分析/微积分，在 $\mathbb{Q}$ 上纯代数成立）；反复剥离正根结合鸽巢原理即得同时非根引理。
  - Lean 形式化路径：`HittingSet/Univariate.lean` 实现 `uniTestPoints`、`uni_sparse_pit_complete`、`uni_sparse_pit_iff`、`exists_uni_witness`，以及 `UniPoly.signVariations`、`signVariations_mul_X_sub_pos`、`card_pos_roots_le_signVariations`、`card_pos_roots_lt_sparsity`、`posNatPoints`、`exists_pos_witness`、`exists_simultaneous_pos_nonroot`。
- **反例/边界测试**：$g = 0$（稀疏度 0，任意 $m \ge 0$ 均满足）；稀疏度超界反例 $g(t) = (t - 1)(t - 2)$（稀疏度 3，在 $T_2 = \{1, 2\}$ 上全零但非零），验证 `hsp : g.sparsity ≤ m` 假设必要。
- **验收**：覆盖从真实稀疏度 $r$ 扩充到 $2s$ 的情形；公理审计仅含标准公理。
- **输出接口**：`VerifiedDifferentialTesting.HittingSet.uniTestPoints`、`VerifiedDifferentialTesting.HittingSet.uni_sparse_pit_complete`、`VerifiedDifferentialTesting.HittingSet.uni_sparse_pit_iff`、`VerifiedDifferentialTesting.HittingSet.exists_uni_witness`、`VerifiedDifferentialTesting.HittingSet.card_pos_roots_lt_sparsity`、`VerifiedDifferentialTesting.HittingSet.posNatPoints`、`VerifiedDifferentialTesting.HittingSet.exists_simultaneous_pos_nonroot`。
- **状态**：已机械验证。

---

### T10: 多元稀疏命中集完备性与根定理 P0（P2.5 / P0）
- **数学命题**：定义仅依赖公开参数 $(n, d, s)$ 的确定性通用命中集：
  $$H_{n,d,s} = \bigcup_{p \in \mathrm{firstPrimes}(K)} \left\{ \left(2^{j \cdot w_0(p)}, \ldots, 2^{j \cdot w_{n-1}(p)}\right) : 0 \le j < 2s \right\}, \quad K = \binom{2s}{2} n \cdot \operatorname{bitWidth}(d) + 1.$$
  证明：
  1. 对任意 $(d, 2s)$-有界稀疏多项式 $D \in \mathbb{Q}[x_1,\ldots,x_n]$：$D = 0 \iff \forall x \in H_{n,d,s},\ D(x) = 0$；
  2. **根定理 P0**：对任意 $(d, s)$-有界稀疏算术程序 $P, Q \in \mathrm{Program}(n)$（以及带根 SLP $S_1, S_2 \in \mathrm{RootedSLP}(n)$）：
     $$P \equiv Q \iff \forall x \in H_{n,d,s},\ \operatorname{eval}(P, x) = \operatorname{eval}(Q, x),$$
     且不等价时必然在 $H_{n,d,s}$ 内存在具体反例见证。
- **前置假设**：$P, Q \in \mathcal{C}_{n,d,s}$（精确有理数语义，已知或静态推断的 $(d, s)$ 上界）。
- **依赖任务**：T01、T02、T03（程序到差分 PIT 规约）、T06、T07（素数分离与代换保非零）、T09（一元稀疏 PIT）。
- **证明**：
  - 手工思路：若 $D \ne 0$，由 T06+T07 取分离素数 $p$ 使 $g_p \ne 0$ 且 $\operatorname{sparsity}(g_p) \le 2s$；由 T09 取 $j < 2s$ 使 $g_p(2^j) \ne 0$；对应点 $x_{p,j} \in H_{n,d,s}$ 满足 $D(x_{p,j}) = g_p(2^j) \ne 0$。结合 T01–T03 即得 P0（AST 与 SLP 两版）。
  - Lean 形式化路径：`HittingSet/Multivariate.lean` 定义 `testPoint`、`hittingSetForPrime`、`hittingSet`；`HittingSet/Completeness.lean` 证 `exists_hittingSet_witness`、`hittingSet_complete`、`differential_testing_complete`、`slp_differential_testing_complete` 及反例见证推论；`MainTheorem.lean` 导出 `main_differential_testing_complete` 与 `main_slp_differential_testing_complete`。
- **反例/边界测试**：`E01`–`E05`、`n = 0`、`n = 1`、`d = 0`、`SLP_hd_n4_d16_eq`/`neq`（4 变量 16 次稀疏 SLP，网格 83,521 点超时而 P0 仅 364 去重查询即完备验证）。
- **验收**：命中集构造完全黑盒（不访问未知支撑或系数）；内核检查与公理审计通过。
- **输出接口**：`VerifiedDifferentialTesting.HittingSet.hittingSet`、`VerifiedDifferentialTesting.HittingSet.exists_hittingSet_witness`、`VerifiedDifferentialTesting.HittingSet.hittingSet_complete`、`VerifiedDifferentialTesting.HittingSet.differential_testing_complete`、`VerifiedDifferentialTesting.HittingSet.exists_differential_testing_counterexample`、`VerifiedDifferentialTesting.HittingSet.slp_differential_testing_complete`、`VerifiedDifferentialTesting.main_differential_testing_complete`、`VerifiedDifferentialTesting.main_slp_differential_testing_complete`。
- **状态**：已机械验证。

---

### T11: 命中集数量上界（P3.1）
- **数学命题**：对任意 $n, d, s \in \mathbb{N}$：
  $$|H_{n,d,s}| = 2s \cdot \left(\frac{2s(2s-1)}{2} \cdot n \cdot \operatorname{bitWidth}(d) + 1\right) \le 4 s^3 n \cdot \operatorname{bitWidth}(d) + 2s.$$
  特别地当 $d = 0$ 时 $|H_{n,0,s}| = 2s$；且任意无重复子集（包括可计算去重版本 `hittingSetDedup n d s`）的基数均不超过 $|H_{n,d,s}|$。
- **前置假设**：$n, d, s \in \mathbb{N}$。
- **依赖任务**：T06（`firstPrimes_length`）、T10（`hittingSet` 定义）。
- **证明**：
  - 手工思路：`hittingSet` 由 `firstPrimes K` 经 `flatMap` 展开，每个素数贡献恰 $2s$ 个点，故精确长度 $2sK$；结合 $\binom{2s}{2} \le 2s^2$ 得多项式封闭上界；对去重列表用无重复子集长度引理 `nodup_length_le_of_subset` 证去重不增长度。
  - Lean 形式化路径：`HittingSet/UpperBound.lean` 证 `hittingSetForPrime_length`、`hittingSet_length`、`hittingSet_length_eq`、`hittingSet_length_le_poly`、`hittingSet_length_deg_zero`，并实现可计算去重 `pointEqBool`、`dedupPoints`、`hittingSetDedup` 及 `hittingSetDedup_length_le`。
- **反例/边界测试**：$d = 0$（`reg_d0_hittingSet_length`: $|H_{3,0,2}| = 4$）；高次稀疏基准 Suite B（$n=4, s=2, d=65536$ 时网格为 $1.84 \times 10^{19}$，而 $2sK = 1,636$）。
- **验收**：精确等式、封闭多项式上界、$d = 0$ 边界与去重上界全部机械验证通过。
- **输出接口**：`VerifiedDifferentialTesting.HittingSet.hittingSet_length`、`VerifiedDifferentialTesting.HittingSet.hittingSet_length_eq`、`VerifiedDifferentialTesting.HittingSet.hittingSet_length_le_poly`、`VerifiedDifferentialTesting.HittingSet.hittingSet_length_deg_zero`、`VerifiedDifferentialTesting.HittingSet.hittingSetDedup`、`VerifiedDifferentialTesting.HittingSet.hittingSetDedup_length_le`。
- **状态**：已机械验证。

---

### T11B: 输入位长与生成复杂度（P3.2）
- **数学命题**：设 $K = \mathrm{primeCount}(n, d, 2s)$，$p_{\max} = \max(\mathrm{firstPrimes}(K))$。证明：
  1. $p_{\max} \le 8 K (\operatorname{bitWidth}(K) + 1)$；
  2. 每个测试点每个坐标均为正自然数 $2^{j \cdot w_i(p)}$ 的有理数嵌入，其二进制位长满足 $\operatorname{natBitLength}(2^{j \cdot w_i(p)}) \le 1 + (2s - 1)(p_{\max} - 1)$；
  3. 整个命中集的总输入编码位长满足
     $$\operatorname{totalEncodingBits}(n, d, s) \le |H_{n,d,s}| \cdot n \cdot (1 + (2s - 1)(p_{\max} - 1)),$$
     并进一步给出关于 $(n, s, \operatorname{bitWidth}(d))$ 的显式对数因子紧上界（`totalEncodingBits_le_closed_form`）与纯多项式上界（`totalEncodingBits_le_poly`）；
  4. 在抽象验证成本模型 `CostModel` 下，总验证成本满足分解不等式 $T_{\mathrm{verify}} \le T_{\mathrm{analysis}} + T_{\mathrm{gen}} + |H| \cdot (B_P + B_Q + B_C)$。
- **前置假设**：$n, d, s \in \mathbb{N}$；抽象成本模型中各单点求值上界 $B_P, B_Q$ 与比较上界 $B_C$ 作为外部参数显式分离。
- **依赖任务**：T06（`firstPrimes_le_bound`）、T11（`hittingSet_length_le_poly`、`primeCount_two_mul_le`）。
- **证明**：
  - 手工思路：先证 $\operatorname{natBitLength}(2^e) = e + 1$，结合 $j \le 2s - 1$ 与 $w_i(p) \le p - 1 \le p_{\max} - 1$ 得单坐标位长界，逐层求和得单点、单素数块及总位长界；再代入 `firstPrimes_le_bound` 与 T11 长度界导出封闭上界；抽象成本分解由有限列表求和单调性直接证明。
  - Lean 形式化路径：`HittingSet/EncodingComplexity.lean` 定义 `coordExp`、`coordVal`、`natBitLength`、`pMax`、`pointBitLength`、`totalEncodingBits`、`CostModel`、`totalVerifyCost`，证明全部位长上界与成本分解定理。
- **反例/边界测试**：重复平方 SLP（`repSquareSLP k` 计算 $x^{2^k}$，仅需 $k+1$ 条指令却产生 $\Omega(2^k)$ 输出位长）验证了路线 P3.2 的核心警示——输入位长多项式界**不能**自动推出精确有理数求值的多项式位时间；基准 Suite A 中 `P5_mv_d8_eq` 在 P0 下最大单坐标位长达 17,179 bits、证书达 33.9 MB，直观展示了位长随 $s$ 增长的实际成本。
- **验收**：**边界声明**——Lean 4 机械验证了最大素数界、坐标/总编码位长多项式界及抽象 `CostModel` 成本分解；**未**在 Lean 内核中构造图灵机/RAM 步数级生成时间模型，且明确排除对任意重复平方 SLP 宣称无条件多项式精确求值位复杂度。公理审计仅含标准公理。
- **输出接口**：`VerifiedDifferentialTesting.HittingSet.pMax`、`VerifiedDifferentialTesting.HittingSet.pMax_le_poly`、`VerifiedDifferentialTesting.HittingSet.coordBitLength_le`、`VerifiedDifferentialTesting.HittingSet.totalEncodingBits_le`、`VerifiedDifferentialTesting.HittingSet.totalEncodingBits_le_closed_form`、`VerifiedDifferentialTesting.HittingSet.totalEncodingBits_le_poly`、`VerifiedDifferentialTesting.HittingSet.CostModel`、`VerifiedDifferentialTesting.HittingSet.totalVerifyCost_le`、`VerifiedDifferentialTesting.HittingSet.hittingSet_totalVerifyCost_le`。
- **状态**：已机械验证（上述范围边界已显式标注）。

---

### T12: 固定通用测试集数量下界（P3.3）
- **数学命题**：对任意 $n, d, s \in \mathbb{N}$ 及任意固定有限测试集 $H \subseteq \mathbb{Q}^n$，若 $H$ 对全体 $(d, s)$-有界稀疏算术程序完备（即 $\forall P, Q \in \mathcal{C}_{n,d,s},\ (\forall x \in H,\ \operatorname{eval}(P, x) = \operatorname{eval}(Q, x)) \Rightarrow P \equiv Q$），则必有：
  $$|H| \ge \min\bigl(2s,\ (d + 1)^n\bigr).$$
  等价地，若 $|H| < \min(2s, (d+1)^n)$，则存在显式 $(d, s)$-有界稀疏程序对 $P, Q$ 在 $H$ 上完全一致却语义不等价。
- **前置假设**：固定、非自适应、对整个类别 $\mathcal{C}_{n,d,s}$ 通用的黑盒测试集 $H$；不自动适用于读取程序结构的白盒算法。
- **依赖任务**：T02（`equiv_iff_polynomial_sub_eq_zero`）、T03（`IsBoundedSparse`）及 `Algebra/LinearNullspace.lean` 的有理数域高斯消元核向量存在定理 `exists_nonzero_kernel_vec_list`。
- **证明**：
  - 手工思路：枚举 $\{0,\ldots,d\}^n$ 全部 $(d+1)^n$ 个互异单项式，取前 $q = \min(2s, (d+1)^n)$ 个。当 $|H| < q$ 时，$|H| \times q$ 求值矩阵 $M_{x,j} = \mathrm{mon}_j(x)$ 在 $\mathbb{Q}$ 上必有非零核向量 $c$（由行数归纳高斯消元证得），由此构造在 $H$ 上全零的非零多项式 $D = \sum_j c_j \mathrm{mon}_j$（稀疏度 $\le q \le 2s$）。将 $D.\mathrm{terms}$ 拆为前 $s$ 项 $f_1$ 与剩余项取负 $f_2$（各有至多 $s$ 项且 $f_1 - f_2 = D$），再综合为具体程序 `programOfMvPoly f₁` 与 `programOfMvPoly f₂` 即得反例对。
  - Lean 形式化路径：`Algebra/LinearNullspace.lean` 证 `exists_nonzero_kernel_vec`、`exists_nonzero_kernel_vec_list`；`HittingSet/LowerBound.lean` 构造 `allBoundedMonomials` 与 `programOfMvPoly`，证 `exists_vanishing_nonzero_poly`、`exists_indistinguishable_pair_of_lt` 与 `hitting_set_lower_bound`；`MainTheorem.lean` 通过 `main_hittingSet_bounds` 与 T11 联合导出。
- **反例/边界测试**：`tests/Tests/Regression.lean` 中 `reg_lower_bound_n2_d1_s2`（$n=2, d=1, s=2 \Rightarrow |H| \ge 4$）与 `reg_single_point_insufficient`（单点集 $[(1,1)]$ 必然漏检不等价程序对，呼应 `E05`）。
- **验收**：核向量存在性、支撑拆分与程序综合全部零依赖机械验证通过；公理审计仅含标准公理。
- **输出接口**：`VerifiedDifferentialTesting.Algebra.exists_nonzero_kernel_vec`、`VerifiedDifferentialTesting.Algebra.exists_nonzero_kernel_vec_list`、`VerifiedDifferentialTesting.HittingSet.exists_vanishing_nonzero_poly`、`VerifiedDifferentialTesting.HittingSet.exists_indistinguishable_pair_of_lt`、`VerifiedDifferentialTesting.HittingSet.hitting_set_lower_bound`、`VerifiedDifferentialTesting.main_hittingSet_bounds`。
- **状态**：已机械验证。

---

### T13: 静态分析正确性（P4.1）
- **数学命题**：定义组合静态分析器 `inferBounds : Program n → Nat × Nat`（按路线 P4.1 规则表）及 $O(k)$ 线性时间 DAG/SLP 静态分析器 `inferBoundsSLP` / `inferBoundsRootedSLP`（不展开共享子表达式），证明：
  1. `inferBounds_sound` 与 `inferBounds_sparsity_pos`：对所有 $P : \mathrm{Program}\ n$，若 $(d, s) = \operatorname{inferBounds}(P)$，则 $P \in \mathcal{C}_{n,d,s}$ 且 $s \ge 1$；
  2. `inferBoundsRootedSLP_sound` 与 `inferBoundsRootedSLP_sparsity_pos`：对所有 $S : \mathrm{RootedSLP}\ n$，若 $(d, s) = \operatorname{inferBoundsRootedSLP}(S)$，则 $S \in \mathcal{C}^{\mathrm{SLP}}_{n,d,s}$ 且 $s \ge 1$；
  3. 对程序对 $(P, Q)$ 与 $(S_1, S_2)$，联合上界 `combinedBounds` / `combinedBoundsSLP` 同时对左右两程序可靠且稀疏度上界 $\ge 1$。
- **前置假设**：任意有限 `Program n` 或 `RootedSLP n`。
- **依赖任务**：T01（`toMvPoly`、`toMvPolySLP`）、T03（`IsBoundedSparse`、`IsBoundedSparseSLP` 及单调性）。
- **证明**：
  - 手工思路：对 AST 结构和 SLP 的 `snoc` 序列归纳，分别应用 `MvPoly` 的常量、变量、加法、减法、乘法次数与稀疏度上界引理；`combinedBounds` 由最大值的单调性推出。
  - Lean 形式化路径：`Verification/StaticAnalysis.lean` 实现 `inferBounds`、`inferBoundsSLPArray`、`inferBoundsSLP`、`inferBoundsRootedSLP`、`combinedBounds`、`combinedBoundsSLP`，并证全部可靠性与正性定理。
- **反例/边界测试**：零抵消（`E03` 推断 $(1, 2)$ 过近似真实 $(0, 0)$）、共享 DAG（`reg_repSquare_bounds`: `repSquareSLP k` 精确推断 $(2^k, 1)$，无展开爆炸）、`E06`（`e06_exponential_sparsity_blowup`: 证明 `inferBounds (prodPlusOne k)` 的稀疏度上界恰为 $2^k$，动机化 P5）。
- **验收**：覆盖全部 5 种 AST/SLP 构造子及共享 DAG 线性分析；公理审计仅含标准公理。
- **输出接口**：`VerifiedDifferentialTesting.Verification.inferBounds`、`VerifiedDifferentialTesting.Verification.inferBounds_sparsity_pos`、`VerifiedDifferentialTesting.Verification.inferBounds_sound`、`VerifiedDifferentialTesting.Verification.inferBoundsSLP`、`VerifiedDifferentialTesting.Verification.inferBoundsSLP_sound`、`VerifiedDifferentialTesting.Verification.inferBoundsRootedSLP_sparsity_pos`、`VerifiedDifferentialTesting.Verification.inferBoundsRootedSLP_sound`、`VerifiedDifferentialTesting.Verification.combinedBounds`、`VerifiedDifferentialTesting.Verification.combinedBounds_sound`、`VerifiedDifferentialTesting.Verification.combinedBoundsSLP_sound`。
- **状态**：已机械验证。

---

### T14: 测试集生成器正确性（P4.2）
- **数学命题**：构造可执行测试集生成器 `generateHittingSet n d s`（对每个素数 $p$ 用 $O(n)$ 迭代模乘预计算权重数组 `computeWeights n d p`，再直接用自然数幂转有理数 `((2 ^ (j * w) : Nat) : Rat)` 生成测试点）及去重生成器 `generateHittingSetDedup n d s`，证明其输出列表与数学规范 `HittingSet.hittingSet n d s` **逐元素严格相等**：
  $$\operatorname{generateHittingSet}(n, d, s) = \operatorname{hittingSet}(n, d, s),$$
  且去重生成器保持成员等价并满足长度界。
- **前置假设**：$n, d, s \in \mathbb{N}$。
- **依赖任务**：T10（`HittingSet.hittingSet`）、T11（`hittingSetDedup`）、T11B（`testPoint_eq_natCast`）。
- **证明**：
  - 手工思路：对尾递归辅助函数 `computeWeightsAux` 归纳，利用 `(a % p * b) % p = (a * b) % p` 证明数组第 $i$ 项严格等于 $(d+1)^i \bmod p$；由 `testPoint_eq_natCast` 得每个生成点等于 `testPoint n d p j`；进而在列表与 `flatMap` 上提升为严格列表相等。
  - Lean 形式化路径：`Verification/DifferentialTesting.lean` 第 1 节实现 `computeWeightsAux`、`computeWeights`、`generatePointFromWeights`、`generateHittingSetForPrime`、`generateHittingSet`、`generateHittingSetDedup` 及对应正确性定理。
- **反例/边界测试**：`n = 0`（空数组）、`d = 0`（`firstPrimes 1 = [2]`，见 `e04_verify_direct`）、$s \ge 1$ 时非空性 `generateHittingSet_ne_nil`；Python 测试 `test_first_primes_and_sparse_params_match_generator` 独立核对生成器输出点集与参数。
- **验收**：精确列表相等定理通过内核检查；公理审计仅含标准公理。
- **输出接口**：`VerifiedDifferentialTesting.Verification.computeWeights_getElem`、`VerifiedDifferentialTesting.Verification.generatePointFromWeights_eq_testPoint`、`VerifiedDifferentialTesting.Verification.generateHittingSet`、`VerifiedDifferentialTesting.Verification.generateHittingSet_eq`、`VerifiedDifferentialTesting.Verification.mem_generateHittingSet_iff`、`VerifiedDifferentialTesting.Verification.generateHittingSetDedup_eq`。
- **状态**：已机械验证。

---

### T15: 验证器总正确性（P4.2，含 T15a–T15d 与 SLP 验证器）
- **数学命题**：实现无预算验证器 `verifyEquivalence`（AST）与 `verifyEquivalenceSLP`（共享 DAG），以及带显式资源上限（`maxQueries`、`maxPrimes`、`maxCoordBits`）的预算验证器 `verifyEquivalenceBudgeted`，证明：
  - **T15a**：`verifyEquivalence P Q = .equivalent → ProgramEquivalent P Q`；
  - **T15b**：`verifyEquivalence P Q = .notEquivalent x a b → a = eval P x ∧ b = eval Q x ∧ a ≠ b ∧ ¬ ProgramEquivalent P Q`；
  - **T15c**：`verifyEquivalence` 按列表结构递归必然终止（内核保证），永不返回 `.unknown`，且 `verifyEquivalence P Q = .equivalent ↔ ProgramEquivalent P Q`（`verifyEquivalence_total`）；
  - **T15d**：`verifyEquivalenceBudgeted` 在返回 `.equivalent` 或 `.notEquivalent` 时同样严格可靠（预算耗尽只返回 `.unknown`，永不伪造 `.equivalent`）；
  - **SLP 对偶**：`verifyEquivalenceSLP_complete` 与 `verifyEquivalenceSLP_total`。
- **前置假设**：任意有限 `Program n` 或 `RootedSLP n` 及任意 `ResourceBudget`。
- **依赖任务**：T02、T03、T10、T13（`combinedBounds_sound`、`combinedBoundsSLP_sound`）、T14（`mem_generateHittingSet_iff`）。
- **证明**：
  - 手工思路：先证扫描器 `scanPoints` 与 `scanPointsBudgeted` 的完备/可靠引理（结构归纳），再结合 T13 得到的有界稀疏前提、T14 的生成器一致性和 T10 的根定理 P0 即可导出全部 T15a–T15d 与 SLP 总正确性定理。
  - Lean 形式化路径：`Verification/DifferentialTesting.lean` 定义 `VerifyResult`、`ResourceBudget`、`scanPoints`、`scanPointsBudgeted` 与三类验证器，证 `verifyEquivalenceBudgeted_zero_queries_unknown`；`Verification/Correctness.lean` 证全部 T15a–T15d 与 SLP 总正确性定理。
- **反例/边界测试**：`E01`–`E05`、`E08`（素数预算 0、查询预算 0、坐标位长预算不足均严格返回 `.unknown`）、`Regression.lean` 第 7 节（部分预算返回 `.unknown`，充足预算返回 `.equivalent`）；Python 基准 Suite D（预算扫描 8 档查询预算 + 6 档位长预算，15 个基准用例全过程 **0 例假等价**）。
- **验收**：总正确性与预算安全性全部机械验证；无资源限制版终止性由 Lean 结构递归检查器保证；公理审计仅含标准公理。
- **输出接口**：`VerifiedDifferentialTesting.Verification.verifyEquivalence`、`VerifiedDifferentialTesting.Verification.verifyEquivalenceBudgeted`、`VerifiedDifferentialTesting.Verification.verifyEquivalenceSLP`、`VerifiedDifferentialTesting.Verification.verifyEquivalence_equivalent_sound`、`VerifiedDifferentialTesting.Verification.verifyEquivalence_notEquivalent_sound`、`VerifiedDifferentialTesting.Verification.verifyEquivalence_never_unknown`、`VerifiedDifferentialTesting.Verification.verifyEquivalence_complete`、`VerifiedDifferentialTesting.Verification.verifyEquivalence_total`、`VerifiedDifferentialTesting.Verification.verifyEquivalenceBudgeted_equivalent_sound`、`VerifiedDifferentialTesting.Verification.verifyEquivalenceBudgeted_notEquivalent_sound`、`VerifiedDifferentialTesting.Verification.verifyEquivalenceSLP_total`。
- **状态**：已机械验证。

---

### T16: 证书检查器正确性（P4.3）
- **数学命题**：定义自包含等价证书 `EqCertificate n` 与反例证书 `NeqCertificate n`、证书生成器 `produceEqCertificate` / `produceNeqCertificate` 及独立布尔检查器 `checkEq` / `checkNeq`，证明：
  1. `checkEq_sound`：$\operatorname{checkEq}(P, Q, \pi) = \mathrm{true} \Rightarrow P \equiv Q$；
  2. `checkNeq_sound`：$\operatorname{checkNeq}(P, Q, \pi) = \mathrm{true} \Rightarrow P \not\equiv Q$；
  3. 生成器有效性：`produceEqCertificate_valid`、`produceNeqCertificate_valid`；
  4. 生成完备性：`produceEqCertificate_of_equiv`、`produceNeqCertificate_of_not_equiv`。
- **前置假设**：任意 `Program n` 与任意（可能来自不可信外部求解器的）证书对象 `cert`。
- **依赖任务**：T10（`differential_testing_complete`）、T13（`combinedBounds_sound`）、T14（`mem_generateHittingSet_iff`）、T15（`verifyEquivalence`）。
- **证明**：
  - 手工思路：`checkEq` 绝不信任证书声明的上界、素数表或求值记录——它独立核验 $d_0 \le \pi.\mathrm{degBound}$、$s_0 \le \pi.\mathrm{sparsityBound}$、素数表精确匹配、`hittingSet` 全点覆盖，并对每条记录重新求值 `eval P` 与 `eval Q`。由 `IsBoundedSparse.mono` 与 P0 即推出 $P \equiv Q$。`checkNeq` 独立重算见证点并检验输出不等，直接推出 $\neg(P \equiv Q)$。模块文档清晰界定了可信计算基（TCB 仅含 Lean 内核、语义定义及 `checkEq`/`checkNeq`，排除外部生成器与优化求解器）。
  - Lean 形式化路径：`Verification/Certificate.lean` 完整定义数据结构、生成器、独立检查器及全部 6 个主定理；`MainTheorem.lean` 汇总于 `main_end_to_end_verifier`。
- **反例/边界测试**：`tests/Tests/Examples.lean` 的 `E07` 套件内核验证了 7 种篡改证书全部被拒绝（`e07_reject_underestimated_sparsity`、`e07_reject_underestimated_deg`、`e07_reject_dropped_record`、`e07_reject_forged_valP`、`e07_reject_tampered_primes`、`e07_reject_forged_neq_equal`、`e07_reject_forged_neq_val`）；Python 套件 `test_E07_negative_certificate_forgery_tests` 与 `test_E07_hardening_rejects_float_bool_and_inflated_mbv` 验证了全部负例及 4 项类型/元数据加固。
- **验收**：可靠性、完备性与全部负例均通过内核检查；TCB 已显式记录；公理审计仅含标准公理。
- **输出接口**：`VerifiedDifferentialTesting.Verification.EqCertificate`、`VerifiedDifferentialTesting.Verification.NeqCertificate`、`VerifiedDifferentialTesting.Verification.checkEq`、`VerifiedDifferentialTesting.Verification.checkNeq`、`VerifiedDifferentialTesting.Verification.checkEq_sound`、`VerifiedDifferentialTesting.Verification.checkNeq_sound`、`VerifiedDifferentialTesting.Verification.produceEqCertificate_valid`、`VerifiedDifferentialTesting.Verification.produceNeqCertificate_valid`、`VerifiedDifferentialTesting.Verification.produceEqCertificate_of_equiv`、`VerifiedDifferentialTesting.Verification.produceNeqCertificate_of_not_equiv`、`VerifiedDifferentialTesting.main_end_to_end_verifier`。
- **状态**：已机械验证。

---

### T17: 乘积结构非零性及组合测试（P5.1）
- **数学命题**：
  1. **整环乘积判据**：对任意多项式列表 $fs \subseteq \mathbb{Q}[x_1,\ldots,x_n]$，$\prod_{f \in fs} f = 0 \iff \exists f \in fs,\ f = 0$。
  2. **黑盒同时乘积命中集**：构造仅依赖 $(n, m, d, s)$ 的确定性通用命中集 `prodHittingSet n m d s`，基数严格等于
     $$\mathrm{familyPrimeCount}(m, n, d, s) \cdot (m(s - 1) + 1) = O\bigl(m^2 s^3 n \log(d+1) + m s\bigr),$$
     完全避免 $s^m$ 展开爆炸，并证明对任意至多 $m$ 个 $(d, s)$-有界稀疏因子的乘积 $\prod f_j$，其恒为零当且仅当在 `prodHittingSet n m d s` 上全零。
- **前置假设**：域为有序零特征域 $\mathbb{Q}$（依赖笛卡尔符号法则的正根上界）；因子个数 $\le m$，每因子 $(d, s)$-有界稀疏。
- **依赖任务**：T06（`exists_separating_prime_family`）、T07（`substPoly_ne_zero_of_collision_free`、`substPoly_sparsity_le`）、T09（`exists_simultaneous_pos_nonroot`）。
- **证明**：
  - 手工思路：Part A 由 `MvPoly.mul_eq_zero` 对列表归纳即得。Part B 若 $\prod f_j \ne 0$ 则所有 $f_j \ne 0$；先由 T06 族分离定理取**单个**素数 $p$ 同时分离所有 $m$ 个因子的支撑，使所有一元代换因子 $g_j = \mathrm{substPoly}(d, p, f_j)$ 均非零且 $s$-稀疏；再由 T09 同时正整数非根引理取**单个** $u \in \{1,\ldots,m(s-1)+1\}$ 同时避开所有 $g_j$ 的正根，从而 $\prod f_j(\mathrm{substPoint}(n, d, p, u)) = \prod g_j(u) \ne 0$。
  - Lean 形式化路径：`OpenProblems/ProductStructure.lean` 实现 `mvPolyProd`、`prodHittingSet`，证明 `mvPolyProd_eq_zero_iff`、`mvPolyProd_ne_zero_iff`、`prodHittingSet_length`、`prodHittingSet_complete`。
- **反例/边界测试**：空乘积 $fs = []$（值为 1，非零）；含零因子的乘积（整环判据直接为零）；对比无同时性保证的逐因子命中集（不同因子可能在不同点非零而乘积在每点为零），证明同时分离 + 同时非根的必要性。
- **验收**：精确多项式基数与黑盒同时命中完备性全部机械验证；公理审计仅含标准公理。
- **输出接口**：`VerifiedDifferentialTesting.OpenProblems.mvPolyProd`、`VerifiedDifferentialTesting.OpenProblems.mvPolyProd_eq_zero_iff`、`VerifiedDifferentialTesting.OpenProblems.mvPolyProd_ne_zero_iff`、`VerifiedDifferentialTesting.OpenProblems.prodHittingSet`、`VerifiedDifferentialTesting.OpenProblems.prodHittingSet_length`、`VerifiedDifferentialTesting.OpenProblems.prodHittingSet_complete`。
- **状态**：已机械验证。

---

### T18: 特定结构下的加法抵消分析（P5.2）
- **数学命题**：考虑 $m$ 个互不相交单变量 $t_0,\ldots,t_{m-1}$ 上 $k$ 个乘积之和
  $$F(t_0,\ldots,t_{m-1}) = \sum_{i=0}^{k-1} \prod_{j=0}^{m-1} G_{i,j}(t_j),$$
  其中每个一元因子 $G_{i,j} \in \mathbb{Q}[t_j]$ 的稀疏度 $\le s$。定义以 $(u,\ldots,u)$ 为中心、取值集为 $V$、半径为 $r$ 的海明球 `hammingBall m r u V`（基数 $\le (m|V| + 1)^r$）。证明：
  1. **归纳海明球消元定理**：若存在 $u \in \mathbb{Q}$ 使所有非零因子 $G_{i,j}(u) \ne 0$（特别地，对任意所有 $u \in \{1,\ldots, k m (s-1) + 1\}$ 普遍成立时必然命中至少一个这样的 $u$），且 $F$ 在 `hammingBall m (k - 1) u (posNatPoints (k * s))` 上恒为零，则 $F = 0$（作为形式多项式）；
  2. **$k = 2$ 刚性比例推论**：若两个由非零分块一元因子构成的乘积相等 $\prod_j a_j(t_j) = \prod_j b_j(t_j)$，则必存在非零标量 $\lambda_j \in \mathbb{Q}^\times$ 使得 $a_j = \lambda_j b_j$ 且 $\prod_j \lambda_j = 1$。
- **前置假设**：已知两两不相交的 $m$ 块单变量结构、有序零特征域 $\mathbb{Q}$、顶层扇入 $k$、单因子稀疏度 $\le s$。
- **依赖任务**：T09（`exists_pos_witness`、`exists_simultaneous_pos_nonroot`）、T17（乘积结构基础）。
- **证明**：
  - 手工思路：在一般加权形式 $F(t_0,\ldots,t_{m-1}) = \sum_{i=0}^{k-1} w_i \prod_{j=0}^{m-1} G_{i,j}(t_j)$（`sumProdMvPolyWeighted w G`）上对 $(k, m)$ 作字典序归纳（外层归纳 $k$，内层归纳 $m$）。当 $k = 0$ 时多项式为空和 $0$；当 $m = 0$ 时退化为常数 $\sum_i w_i$，直接代入空点 $t_0$ 即得 $\sum_i w_i = 0$。当 $k = k' + 1$ 且 $m = m' + 1$ 时分情况：若 $G_{0,0} = 0$，则第 $0$ 行恒为零，直接删去第 $0$ 行并对 $k'$ 应用外层归纳假设；否则 $G_{0,0} \ne 0$，故 $G_{0,0}(u) \ne 0$。第一步（对 $m'$ 的内层归纳）：令首坐标 $t_0 = u$，对任意半径 $k'$ 的 $m'$ 维海明球点 $t'$，前置 $u$ 不增加海明权重，故切片多项式 $F(u, t')$ 在该海明球上全零，由内层归纳得 $F(u, t') \equiv 0$。第二步（对 $k'$ 的外层归纳）：对每个 $v \in V = \mathrm{posNatPoints}((k'+1)s)$，构造消去第 $0$ 行的 $k'$ 项 $m'$ 元多项式 $H_v(t') = G_{0,0}(u) F(v, t') - G_{0,0}(v) F(u, t')$；对任意半径 $k' - 1$ 的海明球点 $t'$，前置 $v$ 至多使海明权重加 $1$ 仍落在半径 $k'$ 球内，故 $H_v(t') = 0$，由外层归纳得 $H_v \equiv 0$。第三步（笛卡尔正根上界）：对任意尾单项式 $\alpha \in \mathbb{N}^{m'}$，考察系数一元多项式 $c_\alpha(t_0) = \mathrm{headCoeffPoly}(w, G, \alpha)$（稀疏度 $\le (k'+1)s$）；从 $H_v \equiv 0$ 与 $F(u, t') \equiv 0$ 提取 $\alpha$ 的系数得 $G_{0,0}(u) \cdot c_\alpha(v) = 0$ 对所有 $v \in V$ 成立，因 $G_{0,0}(u) \ne 0$ 得 $c_\alpha$ 在全部 $(k'+1)s$ 个正整数点上为零，由 T09 笛卡尔符号法则推得 $c_\alpha \equiv 0$，从而 $F$ 的每个单项式系数皆为零。
  - Lean 形式化路径：`OpenProblems/Cancellation.lean` 构造 `liftUniToMv`、`sumProdMvPolyWeighted`、`sumProdMvPoly`、`hammingBall`，证明 `hammingBall_length_le`、`sumProdMvPolyWeighted_eq_zero_of_hammingBall`、`sumProdMvPoly_eq_zero_of_hammingBall`、`sumProdMvPoly_eq_zero_of_hammingBall_all_u` 与 `two_product_cancellation_proportional`。
- **反例/边界测试**：对角线恒零反例——`P5_k2_diag_vanish_neq`（$x_0(x_1+1) - (x_0+1)x_1$ 在全部对角点 $(u, u)$ 恒为零，证明海明半径 $r \ge 1$ 不可或缺）与 `P5_k3_diag_vanish_neq`（3 项和在全部对角点 $(u, u, u)$ 恒为零），以及 `P5_k3_cancel_eq`（3 项非平凡完全抵消），全部由 `experiments/tests/test_vdt.py` 实测通过。
- **验收**：对任意 $k \in \mathbb{N}$ 的一般归纳消元与 $k = 2$ 比例结构推论均机械验证通过；公理审计仅含标准公理。
- **输出接口**：`VerifiedDifferentialTesting.OpenProblems.hammingBall`、`VerifiedDifferentialTesting.OpenProblems.hammingBall_length_le`、`VerifiedDifferentialTesting.OpenProblems.sumProdMvPoly`、`VerifiedDifferentialTesting.OpenProblems.sumProdMvPolyWeighted_eq_zero_of_hammingBall`、`VerifiedDifferentialTesting.OpenProblems.sumProdMvPoly_eq_zero_of_hammingBall`、`VerifiedDifferentialTesting.OpenProblems.sumProdMvPoly_eq_zero_of_hammingBall_all_u`、`VerifiedDifferentialTesting.OpenProblems.two_product_cancellation_proportional`。
- **状态**：已机械验证。

---

### T19a: 结构保持变量代换（P5.3）
- **数学命题**：对任意已知 $m$ 个两两不相交、每块 $b$ 个变量的深度四分块乘积和程序 $F : \mathrm{BlockSumOfProducts}\ m\ b\ k$（每个块内因子均 $(d, s)$-有界稀疏），定义块内同时 Kronecker 模代换 `blockSubstPoint m b d p t`（对块 $j$ 内偏移 $r$ 赋值 $t_j^{(d+1)^r \bmod p}$）及代换后的一元因子矩阵 `blockSubstFactors d p F`。证明：
  1. 求值一致：`sumProdMvPoly (blockSubstFactors d p F)` 在 $t \in \mathbb{Q}^m$ 处的值等于 `evalBlockSOP F (blockSubstPoint m b d p t)`；
  2. **跨项抵消鲁棒的非零性保持**：若 $F$ 的形式多项式 `toMvPolyBlockSOP F ≠ 0`，则只要素数 $p$ 对每个块 $j$ 同时分离该块所有 $k$ 个因子支撑之并（大小至多 $ks$），就有 `sumProdMvPoly (blockSubstFactors d p F) ≠ 0`——即使 $k$ 个乘积项间存在任意复杂的部分加法抵消；
  3. 通用素数存在性：在 `firstPrimes (familyPrimeCount m b d (k * s))` 中必然存在这样的素数 $p$。
- **前置假设**：已知两两不相交的 $m$ 块分块（每块至多 $b$ 个变量），每因子 $(d, s)$-有界稀疏，域 $\mathbb{Q}$。
- **依赖任务**：T06（`exists_separating_prime_family`）、T07（`substExp_mod_eq`、`eval_substPoly`）、T18（`sumProdMvPoly` 系数分解）。
- **证明**：
  - 手工思路：取 `toMvPolyBlockSOP F` 的某个非零系数全局单项式 $\alpha = (\alpha_0, \ldots, \alpha_{m-1})$，其系数为 $\sum_{i=0}^{k-1} \prod_{j=0}^{m-1} \mathrm{coeff}(f_{ij}, \alpha_j) \ne 0$。当 $p$ 在每个块 $j$ 内分离所有 $k$ 个因子支撑之并时，对任意块 $j$ 和任意满足 $\mathrm{substExp}(d, p, \beta_j) = \mathrm{substExp}(d, p, \alpha_j)$ 的支撑单项式 $\beta_j$ 必有 $\beta_j = \alpha_j$。因此代换后 $m$-元多项式在指数向量 $(\mathrm{substExp}(d, p, \alpha_0), \ldots, \mathrm{substExp}(d, p, \alpha_{m-1}))$ 处的系数**严格等于**原非零系数，从而保持非零。再由 T06 族分离定理对 $m$ 个块（每块至多 $ks$ 个单项式）一次取到通用素数。
  - Lean 形式化路径：`OpenProblems/StructuredHittingSet.lean` 第 1–4 节建立块索引双射 `blockIdx`/`blockOf`/`coordOf`、`liftBlockPoly`、`BlockSumOfProducts`，证明 `toMvPolyBlockSOP_coeff`、`eval_sumProdMvPoly_blockSubst`、`blockSubst_ne_zero_of_collision_free` 与 `exists_prime_blockSubst_ne_zero`。
- **反例/边界测试**：若仅对每个因子单独分离而不分离同块内跨项支撑之并，不同项的不同块内单项式可能在模 $p$ 下碰撞并发生虚假抵消；本定理显式对同块 $k$ 项支撑之并作分离，消除了该缺陷。
- **验收**：对任意 $k$ 项任意抵消均严格保持非零；公理审计仅含标准公理。
- **输出接口**：`VerifiedDifferentialTesting.OpenProblems.BlockSumOfProducts`、`VerifiedDifferentialTesting.OpenProblems.evalBlockSOP`、`VerifiedDifferentialTesting.OpenProblems.toMvPolyBlockSOP`、`VerifiedDifferentialTesting.OpenProblems.blockSubstPoint`、`VerifiedDifferentialTesting.OpenProblems.blockSubstFactors`、`VerifiedDifferentialTesting.OpenProblems.eval_sumProdMvPoly_blockSubst`、`VerifiedDifferentialTesting.OpenProblems.blockSubst_ne_zero_of_collision_free`、`VerifiedDifferentialTesting.OpenProblems.exists_prime_blockSubst_ne_zero`。
- **状态**：已机械验证。

---

### T19b: 结构化通用命中集（P5.4）
- **数学命题**：构造仅依赖公开结构参数 $(m, b, d, s, k)$ 的确定性结构化通用命中集：
  $$\mathrm{structuredHittingSet}(m, b, d, s, k) = \left\{\, \mathrm{blockSubstPoint}(m, b, d, p, t) \;\middle|\; p \in \mathcal{S}_{m,b,d,ks},\; u \in \{1,\ldots, k m (s-1)+1\},\; t \in B_{\mathrm{Ham}}(m, k-1, u, \{1,\ldots,ks\}) \,\right\},$$
  证明对任意分块深度四程序 $F : \mathrm{BlockSumOfProducts}\ m\ b\ k$（所有因子 $(d, s)$-有界稀疏）：
  $$(\forall x,\ \operatorname{evalBlockSOP}(F, x) = 0) \iff (\forall x \in \mathrm{structuredHittingSet}(m, b, d, s, k),\ \operatorname{evalBlockSOP}(F, x) = 0).$$
- **前置假设**：已知两两不相交的 $m$ 块分块、每块 $b$ 变量、每因子 $(d, s)$-有界稀疏、域 $\mathbb{Q}$。
- **依赖任务**：T18（`sumProdMvPoly_eq_zero_of_hammingBall_all_u`）、T19a（`exists_prime_blockSubst_ne_zero`、`eval_sumProdMvPoly_blockSubst`、`evalBlockSOP_eq_zero_all_iff`）。
- **证明**：
  - 手工思路：若 $F$ 非零，由 T19a 取素数 $p \in \mathcal{S}_{m,b,d,ks}$ 使代换后分块单变量乘积和 $G_p \ne 0$，且每个一元因子稀疏度仍 $\le s$；由 T18 推出 $G_p$ 不可能在全部 $u \in \{1,\ldots, km(s-1)+1\}$ 的半径 $k-1$ 海明球上全零，故存在 $(u, t)$ 使 `evalBlockSOP F (blockSubstPoint m b d p t) ≠ 0`。
  - Lean 形式化路径：`OpenProblems/StructuredHittingSet.lean` 第 5 节定义 `structuredHittingSet` 并证明 `structuredHittingSet_complete`。
- **反例/边界测试**：`E06_prod_m4_eq`、`E06_prod_m6_eq`、`P5_k2_diag_vanish_neq`、`P5_k3_cancel_eq`、`P5_k3_diag_vanish_neq`、`P5_mv_d8_eq` 在 Python 参考实现中全部通过并对照符号展开完全一致。
- **验收**：完全黑盒构造（不访问未知因子支撑/系数），内核检查与公理审计通过。
- **输出接口**：`VerifiedDifferentialTesting.OpenProblems.structuredHittingSet`、`VerifiedDifferentialTesting.OpenProblems.structuredHittingSet_complete`。
- **状态**：已机械验证。

---

### T19c: 结构化命中集复杂度界（P5.5）
- **数学命题**：对任意 $m, b, d, s, k \in \mathbb{N}$：
  1. **基数上界**：
     $$|\mathrm{structuredHittingSet}(m, b, d, s, k)| \le \mathrm{familyPrimeCount}(m, b, d, ks) \cdot (k m (s - 1) + 1) \cdot (m k s + 1)^{k - 1}.$$
     对任意常数顶层扇入 $k = O(1)$，基数关于 $(m, b, s, \log(d+1))$ 为**多项式**（完全消除 $s^m$ 展开爆炸），仅关于 $k$ 为 $(m k s)^{O(k)}$；特别地 $k = 2$ 时为 $O\bigl(m^3 s^4 b \log(d+1) + m^2 s^2\bigr)$。
  2. **坐标大小与位长上界**：设 $P_{\max} = \mathrm{structuredPrimeUpperBound}(m, b, d, s, k) = 8 K (\operatorname{bitWidth}(K)+1)$（$K = \mathrm{familyPrimeCount}(m, b, d, ks)$），$M = \max(k m (s-1)+1, k s)$。命中集内每一点的每个坐标都是正自然数 $v \in [1, M^{P_{\max} - 1}]$，且二进制位长满足
     $$\operatorname{bitWidth}(v) \le (\operatorname{bitWidth}(M) + 1)(P_{\max} - 1) + 1 = \operatorname{poly}\bigl(m, b, k, s, \log(d+1)\bigr),$$
     对参数 $d$ 仅为对数依赖且对所有参数（含 $k$）均为多项式位长。
- **前置假设**：$m, b, d, s, k \in \mathbb{N}$。
- **依赖任务**：T06（`firstPrimes_le_bound`）、T18（`hammingBall_length_le`）、T19b（`structuredHittingSet`）。
- **证明**：
  - 手工思路：基数上界由三层 `flatMap`/`map` 的长度上界连乘直接推出；坐标上界由 `t j ∈ u :: posNatPoints (k * s)` 得正整数底数 $\le M$，指数 `weight d p r ≤ p - 1 ≤ P_max - 1`，再结合 `bitWidth (a ^ e) ≤ bitWidth a * e + 1` 得位长上界。
  - Lean 形式化路径：`OpenProblems/StructuredHittingSet.lean` 第 6 节证明 `structuredHittingSet_length_le`、`structuredHittingSet_coord_bound`、`structuredHittingSet_bitWidth_bound` 与 $k=2$ 特化 `structuredHittingSet_length_le_two`。
- **反例/边界测试**：Suite C 实测 E06 扩展（$d=1$）：当 $m = 10$ 时，展开项数 $1,024$，P0 稀疏命中集达 $1.72 \times 10^{11}$ 点，而 P5 理论点仅 $50,081$（去重后仅 $821$ 次查询，最大坐标位长仅 $5$ bits，2.00 s 完成等价验证）；$m = 20$ 时 P0 达 $4.61 \times 10^{20}$ 而 P5 理论点仅 $392,161$（最大坐标位长 $6$ bits）。同时明确记录当 $k$ 增长时 $(m k s)^{k-1}$ 呈指数增长（`P5_k3_cancel_eq` 中 $k=3$ 理论点 48,484，去重 724 查询）。
- **验收**：基数界、数值界与位长界全部机械验证并通过公理审计。
- **输出接口**：`VerifiedDifferentialTesting.OpenProblems.structuredHittingSet_length_le`、`VerifiedDifferentialTesting.OpenProblems.structuredPrimeUpperBound`、`VerifiedDifferentialTesting.OpenProblems.structuredBaseUpperBound`、`VerifiedDifferentialTesting.OpenProblems.structuredHittingSet_coord_bound`、`VerifiedDifferentialTesting.OpenProblems.structuredHittingSet_bitWidth_bound`、`VerifiedDifferentialTesting.OpenProblems.structuredHittingSet_length_le_two`。
- **状态**：已机械验证。

---

### T20: 扩展程序类别的等价性定理（P5.6）
- **数学命题**：对任意两个同分块结构的可变深度四程序 $P : \mathrm{BlockSumOfProducts}\ m\ b\ k_1$ 与 $Q : \mathrm{BlockSumOfProducts}\ m\ b\ k_2$（每个因子 $(d, s)$-有界稀疏），证明：
  $$(\forall x \in \mathbb{Q}^{m \times b},\ \operatorname{evalBlockSOP}(P, x) = \operatorname{evalBlockSOP}(Q, x)) \iff (\forall x \in \mathrm{structuredHittingSet}(m, b, d, s, k_1 + k_2),\ \operatorname{evalBlockSOP}(P, x) = \operatorname{evalBlockSOP}(Q, x)).$$
  特别地，取 $k_1 = k_2 = 1$ 得到两个分块因式乘积程序 $\prod_{j=1}^m P_j(x^{(j)})$ 与 $\prod_{j=1}^m Q_j(x^{(j)})$（覆盖 `E06`）的多项式规模完备差分测试等价定理。
- **前置假设**：$P, Q$ 共享相同的已知两两不相交变量分块；每个块内因子 $(d, s)$-有界稀疏；常数顶层扇入 $k_1 + k_2 = O(1)$ 时多项式规模；精确有理数语义 $\mathbb{Q}$。
- **依赖任务**：T15（差分测试验证框架）、T19b（`structuredHittingSet_complete`）、T19c（`structuredHittingSet_length_le`、`structuredHittingSet_bitWidth_bound`）。
- **证明**：
  - 手工思路：当 $m = 0$ 时输入空间为单元素集，且命中集非空直接推出；当 $m \ge 1$ 时构造差分程序 `BlockSumOfProducts.sub P Q`：保留 $P$ 的 $k_1$ 个乘积项，将 $Q$ 的 $k_2$ 个乘积项的首块因子（$j = 0$）取负（`negProgram` 严格保持每个因子的 $(d, s)$-有界稀疏性），从而 $P - Q$ 成为 $k_1 + k_2$ 项的分块乘积和程序，直接代入 T19b 即得等价性定理。
  - Lean 形式化路径：`OpenProblems/StructuredHittingSet.lean` 第 7 节定义 `negProgram`、`BlockSumOfProducts.sub`，证 `evalBlockSOP_sub`、`isBoundedSparse_sub`、`block_differential_testing_complete` 与 `factorized_differential_testing_complete`；`MainTheorem.lean` 导出 `main_structured_depth4_complete`。
  - **可执行工具与证书边界**：P5 扩展等价性定理已完整机械验证于 Lean 4；P5 的端到端可执行验证器（`verify_block_equivalence`）与独立证书检查器（`check_block_eq_certificate`）实现并充分测试于 Python 参考实现 `experiments/vdt/{verifier,certificate}.py`（尚未向 Lean 4 移植 P5 版本的 `checkBlockEq`）。
- **反例/边界测试**：Suite A 与 `test_vdt.py` 完整覆盖：`E06_prod_m4_eq`、`E06_prod_m6_eq`、`E06_prod_m6_neq`、`P5_k2_diag_vanish_neq`、`P5_k3_cancel_eq`、`P5_k3_diag_vanish_neq`、`P5_mv_d8_eq`（4 变量 2×2 块 8 次因子，P0 需 3,928 查询 / 33.9 MB 证书 / 1.95 s，而 P5 仅 121 查询 / 8.2 KB 证书 / 0.16 s 且全部证书检查通过）、空程序及不兼容分块返回 `Unknown`、以及 P5 证书伪造加固回归测试。
- **验收**：Lean 4 扩展等价性定理内核检查与公理审计全部通过；Python 参考实现及 P5 证书检查器通过全部 22 项 `pytest` 测试；上述 Lean/Python 边界已明确记录。
- **输出接口**：`VerifiedDifferentialTesting.OpenProblems.BlockSumOfProducts.sub`、`VerifiedDifferentialTesting.OpenProblems.block_differential_testing_complete`、`VerifiedDifferentialTesting.OpenProblems.factorized_differential_testing_complete`、`VerifiedDifferentialTesting.main_structured_depth4_complete`（Python 对应接口：`vdt.verifier.verify_block_equivalence`、`vdt.certificate.check_block_eq_certificate`）。
- **状态**：已机械验证（Lean 形式化等价性定理已机械验证；P5 可执行证书检查器在 Python 参考实现中验证）。

---

## 4. 独立交叉验证与安全加固汇总（Cross-Verification Summary）

为确保形式化证明与可执行参考实现均无隐患，项目完成了两轮独立交叉审计：

### 4.1 审计一：Lean 4 形式化内核与公理审计
- **全量构建验证**：`lake build VerifiedDifferentialTesting Tests` 全部 59 个构建任务以 0 errors、0 warnings 通过。
- **禁用构造零容忍检查**：扫描全库 28 个 `.lean` 文件（13,575 行），确认代码体中 0 处 `sorry`、0 处 `admit`、0 处自定义 `axiom`、0 处 `native_decide`。
- **逐定理公理审计**：对全部 23 项任务的核心导出定理及 `MainTheorem.lean` 的 5 个顶层汇总定理执行 `#print axioms`，全部仅依赖标准基础公理（`[propext, Quot.sound]` 或 `[propext, Classical.choice, Quot.sound]`）。
- **语义对齐核查**：核实了 `autoImplicit = false` / `relaxedAutoImplicit = false`，确认无隐式假定或弱化结论；明确识别并文档化了 `T11B`（抽象 `CostModel` vs. RAM 步数复杂度、重复平方中间位长增长）与 `T20`（Lean 扩展等价性定理 vs. Python P5 证书检查器）的精确边界。

### 4.2 审计二：Python 参考实现、证书检查器与基准审计（4 项安全加固修复）
独立代码审计检查了 `experiments/vdt/` 的精确有理数实现、静态分析、生成器、预算控制与独立证书检查器，在 `experiments/vdt/certificate.py` 中发现并修复了 **4 项证书检查器边界加固漏洞**，全部补齐于回归测试 `test_E07_hardening_rejects_float_bool_and_inflated_mbv`（`experiments/tests/test_vdt.py`）并通过 `pytest`（22/22 passed）：

1. **拒绝素数表中的浮点型伪造条目**：Python 中 `2.0 == 2` 为真，原相等比较会接受如 `primes=(2.0,)` 或 `tuple(float(p) for p in ...)` 的非精确整数素数列表。修复后通过 `_is_exact_int(p)` 严格校验素数表每一项均为精确 `int`（非 `bool`、非 `float`）。
2. **拒绝整数元数据字段中的布尔值伪造**：Python 中 `bool` 继承自 `int`（`False == 0`、`True == 1`），原检查可能接受如 `L=False, K=True` 或 `num_vars=True` 的类型篡改证书。修复后对 `num_vars`、`degree_bound`、`sparsity_bound`、`L`、`K`、`k`、`m`、`L_max`、`max_block_vars` 统一采用 `_is_exact_int` 严格类型校验。
3. **强制 `dedup` 标志为严格布尔类型**：拒绝将整数 `0`/`1` 作为 `dedup` 字段传入（`isinstance(cert.dedup, bool)`），消除隐式真值转换歧义。
4. **严格校验 `BlockEqCertificate.max_block_vars` 精确相等**：防止在 `BlockEqCertificate` 中人为夸大 `max_block_vars`（例如所有块大小均为 1 却声称 `max_block_vars=2` 并篡改对应 `L_max`/`K`/`primes`），改为强制要求 `cert.max_block_vars == max(len(b) for b in P.blocks)`。

### 4.3 经验基准一致性复核
- 全量重跑 `experiments/run_benchmarks.py`（总耗时 38.70 s，固定种子 `20261212`，全程精确 `fractions.Fraction`），生成 `experiments/results/benchmark_results.json` 与 `experiments/results/summary.md`。
- Suite A 全部 15 个端到端对比用例、Suite B 高次稀疏扩展、Suite C 因子化乘积 E06 扩展与 Suite D 预算扫描（14 档预算配置 × 15 用例，0 例假等价）全部与 Lean 定理结论一致，且所有生成的 P0 与 P5 证书均 100% 通过独立检查器（`cert_valid: true`）。
