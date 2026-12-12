# 基于多项式恒等测试的可证明完备差分测试：研究路线

> **Provably Complete Differential Testing via Polynomial Identity Testing (PIT)**  
> 方向：程序形式化、程序等价性验证、差分测试、代数复杂性、自动定理证明  
> 文档性质：研究计划与可验证命题清单；并非已完成的 Lean 证明或新数学成果。

## 1. 研究目标与边界

### 1.1 开放数学问题

一般算术电路的多项式恒等测试（Polynomial Identity Testing, PIT）去随机化问题：给定使用加、减、乘和常量表示的算术电路，是否存在确定性多项式时间算法，判断其表示的形式多项式是否恒为零？

本项目从受限算术程序出发，将该问题转化为差分测试的数学完备性问题：在不展开整个多项式的情况下，能否构造有限、确定性且规模可控的测试集，使全部测试通过等价于两个程序语义等价？

### 1.2 研究分层

| 层次 | 研究目标 | 状态 |
|---|---|---|
| L0 | 一般算术电路 PIT 去随机化 | 开放问题 |
| L1 | 结构化算术程序的高效完备差分测试 | 研究目标；需针对具体电路类别核查已知结果 |
| L2 | 稀疏算术程序的完备差分测试 | 基于已知 PIT 方法可推导的基础定理 |
| L3 | 语义、代数、复杂度和证书检查的基础引理 | 可独立证明与形式化的任务 |

### 1.3 基础程序模型

定义 $\mathcal C_{n,d,s}$ 为满足以下条件的程序集合：

- 输入为 $x\in\mathbb Q^n$，其中 $n\ge1$；输出为一个有理数。
- 程序为有限、无环的算术表达式或直线程序（straight-line program, SLP），仅使用有理数常量、变量、加法、减法与乘法。
- 无条件分支、无循环、无副作用、无除法运算符；使用精确有理数语义，不考虑溢出和浮点舍入。
- 程序表示的形式多项式每个变量的次数不超过 $d\ge0$，非零单项式数量不超过 $s\ge1$。
- 输入维度、次数上界和稀疏度上界已知，或可由可靠的静态分析证书提供。

定义程序等价性：

$$
P\equiv Q\quad\Longleftrightarrow\quad
\forall x\in\mathbb Q^n,\ \operatorname{eval}(P,x)=\operatorname{eval}(Q,x).
$$

## 2. 根问题 P0：可证明完备的差分测试

构造仅依赖 $n,d,s$ 的有限通用测试集 $H_{n,d,s}\subseteq\mathbb Q^n$，证明：

$$
\boxed{\forall P,Q\in\mathcal C_{n,d,s},\quad
P\equiv Q\iff\forall x\in H_{n,d,s},\ \operatorname{eval}(P,x)=\operatorname{eval}(Q,x)}
$$

并证明测试点数量与生成的输入编码长度均为 $\operatorname{poly}(n,s,\log(d+1))$（常数项按需要计入）。精确执行的位复杂度另行分析，不能直接由测试集规模推出。

| 目标 | 验收条件 |
|---|---|
| 可靠性（Soundness） | 输出反例必能独立验证程序不等价 |
| 完备性（Completeness） | 在前提成立且完整执行测试时，全部通过必推出等价 |
| 确定性（Determinism） | 测试集构造不依赖随机采样 |
| 效率（Efficiency） | 给出测试数量、输入位长及生成复杂度上界 |
| 可检查性（Checkability） | 形式化证明和证书检查器能够独立检查结论 |

## 3. 证明依赖关系

箭头从前置引理指向可由其推导的上级结论。P0 是数学根定理，P4 是其可执行实现，P5 是进一步的开放研究扩展。

```mermaid
flowchart TD
    P11["P1.1 多项式语义"] --> P12["P1.2 等价性规约"]
    P11 --> P13["P1.3 差分结构上界"]
    P12 --> P1["P1 程序到 PIT 的规约"]
    P13 --> P1
    P21["P2.1 单项式唯一编码"] --> P22["P2.2 素数分离"]
    P22 --> P23["P2.3 非零性保持代换"]
    P23 --> P25["P2.5 通用命中集"]
    P24["P2.4 一元稀疏判定"] --> P25
    P25 --> P2["P2 测试集完备性"]
    P22 --> P31["P3.1 数量上界"]
    P25 --> P31
    P31 --> P32["P3.2 生成与输入编码复杂度"]
    P31 --> P3["P3 效率保证"]
    P32 --> P3
    P13 --> P33["P3.3 理论下界（辅助结果）"]
    P1 --> P0["P0 可证明完备差分测试"]
    P2 --> P0
    P3 --> P0
    P11 --> P41["P4.1 静态分析"]
    P41 --> P42["P4.2 验证器总正确性"]
    P0 --> P42
    P42 --> P43["P4.3 证书检查器"]
    P43 --> P4["P4 端到端验证工具"]
    P2 --> P51["P5.1 乘积结构"]
    P51 --> P52["P5.2 加法抵消分析"]
    P52 --> P53["P5.3 结构保持代换"]
    P53 --> P54["P5.4 结构化命中集"]
    P54 --> P55["P5.5 复杂度分析"]
    P55 --> P56["P5.6 扩展等价性定理"]
    P4 --> P56
```

注意：P3.3 是辅助下界，不是 P0 的必要前提。P5 中箭头表示拟采用的研究路线，并非已证明的逻辑蕴含；P5.2–P5.5 必须具体化后才能合成为严格定理。

## 4. P1：程序等价性规约

### P1.1 程序的多项式语义（T01）

**输入：** 有限算术程序 $P$。

**待证明：** 存在形式多项式 $f_P\in\mathbb Q[x_1,\ldots,x_n]$，使

$$\forall x\in\mathbb Q^n,\quad \operatorname{eval}(P,x)=f_P(x).$$

**方法：** 对表达式进行结构归纳，或对 SLP 指令序列作归纳。

**交付：** 程序语法、求值语义、多项式解释器及语义一致性定理。

**验收：** Lean 内核检查通过；包含常量、变量和三种运算的所有语法构造。

### P1.2 语义等价性与 PIT 等价（T02）

**依赖：** P1.1。

定义 $D_{P,Q}=f_P-f_Q$。利用有理数域为无限域，证明

$$\boxed{P\equiv Q\iff D_{P,Q}=0.}$$

**验收：** 双向蕴含均有证明，并明确区分形式多项式相等与函数逐点相等。

### P1.3 差分多项式的结构上界（T03）

**依赖：** P1.1。

若 $P,Q\in\mathcal C_{n,d,s}$，则

$$\operatorname{sparsity}(D_{P,Q})\le2s,\qquad \deg_{x_i}(D_{P,Q})\le d.$$

**方法：** 支撑集包含于两个原多项式支撑集之并；系数抵消只会减少支撑。

**验收：** 正确覆盖零多项式；推荐用支撑上每个指数的界替代零多项式次数约定。

**合成：** P1.1 + P1.2 + P1.3 ⇒ P1。此后只需要为至多 $2s$ 项的多项式建立 PIT。

## 5. P2：构造确定性完备测试集

设 $D\ne0$ 为待检验差分多项式：

$$D(x)=\sum_{j=1}^r c_j\prod_{i=1}^n x_i^{a_{ji}},\qquad 1\le r\le2s,\quad 0\le a_{ji}\le d.$$

其中各指数向量互不相同且 $c_j\ne0$。

### P2.1 单项式唯一编码（T04）

令 $B=d+1$，定义 Kronecker 编码：

$$E(a)=\sum_{i=1}^{n}a_iB^{i-1}.$$

证明在 $a\in\{0,\ldots,d\}^n$ 上：

$$E(a)=E(b)\iff a=b,\qquad 0\le E(a)<B^n.$$

**方法：** 进制表示唯一性；$d=0$ 时只有零指数向量，单独处理。

**验收：** 编码单射性和范围定理均成立。

### P2.2 有限素数集合中的无碰撞映射（T05–T06）

**依赖：** P2.1。

定义 $L=n\lceil\log_2(d+1)\rceil$。对任意由 $r$ 个不同指数向量组成的集合 $A$，考虑

$$M=\prod_{\{a,b\}\subseteq A,\ a\ne b}|E(a)-E(b)|.$$

乘积遍历无序二元子集；空积为 1。由于 $M\ge1$ 且 $\log_2 M\le\binom r2 L$，其不同素因子数量不超过 $\binom r2L$。

取前

$$K=\binom{2s}{2}L+1$$

个素数构成集合 $\mathcal S$，至少存在一个 $p\in\mathcal S$ 不整除 $M$。因此

$$\exists p\in\mathcal S,\quad \forall a,b\in A,\quad a\ne b\Rightarrow E(a)\bmod p\ne E(b)\bmod p.$$

**验收：** T05 证明不同素因子数量界；T06 证明通用素数列表的分离性质。素数列表不依赖未知的支撑集 $A$。

### P2.3 变量代换的非零性保持（T07）

**依赖：** P2.2。

定义 $w_i(p)=B^{i-1}\bmod p$，令

$$g_p(t)=D(t^{w_1(p)},\ldots,t^{w_n(p)}).$$

由于代换后的单项式指数模 $p$ 等于原编码模 $p$，无碰撞素数保证代换后的指数仍互不相同。因此

$$D\ne0\Rightarrow\exists p\in\mathcal S,\quad g_p\ne0.$$

此外有 $\operatorname{sparsity}(g_p)\le2s$，且支撑中的指数不超过 $nd(p-1)$。

**验收：** 给出模同余证明、无碰撞到非零性保持的证明，以及指数和支撑上界。

### P2.4 一元稀疏多项式的完备有限判定（T08–T09）

考虑非零一元多项式

$$g(t)=\sum_{i=1}^r c_it^{e_i},$$

其中 $e_i$ 两两不同。证明对 $T_r=\{2^j:0\le j<r\}$ 有

$$g\ne0\Rightarrow\exists t\in T_r,\quad g(t)\ne0.$$

若所有测试均为零，令 $z_i=2^{e_i}$，则得到线性方程组 $Vc=0$，其中 $V_{ji}=z_i^j$，$j=0,\ldots,r-1$。范德蒙德行列式为

$$\det V=\prod_{i<k}(z_k-z_i)\ne0.$$

故 $c=0$，矛盾。

**验收：** T08 证明不同指数产生不同底数且矩阵可逆；T09 证明命中性质，以及从 $r$ 个测试扩充到 $2s$ 个测试仍保持完备性。

### P2.5 合成多元命中集（T10）

**依赖：** P2.2、P2.3、P2.4。

定义

$$\boxed{H_{n,d,s}=\bigcup_{p\in\mathcal S}\{(2^{jw_1(p)},\ldots,2^{jw_n(p)}):0\le j<2s\}.}$$

**证明链：**

1. 若 $D=0$，则所有测试点求值为零。
2. 若 $D\ne0$，由 P2.2 选择无碰撞素数，由 P2.3 得 $g_p\ne0$。
3. 由 P2.4 存在 $0\le j<2s$ 使 $g_p(2^j)\ne0$。
4. 对应测试点属于 $H_{n,d,s}$，且 $D(x)=g_p(2^j)\ne0$。

从而

$$D=0\iff\forall x\in H_{n,d,s},\ D(x)=0.$$

再结合 P1 得到 P0 的正确性与完备性部分。

**验收：** 形式化证明不访问原多项式的未知支撑或系数来生成测试集；可生成具体反例见证。

## 6. P3：复杂度与下界

### P3.1 测试集数量上界（T11）

**依赖：** P2.2、P2.5。

$$|H_{n,d,s}|\le 2sK=2s\left(\binom{2s}{2}L+1\right)=O(s^3n\log(d+1)+s).$$

去重只会减少测试数量。相比网格测试集 $\{0,\ldots,d\}^n$ 的 $(d+1)^n$ 个测试点，该构造在稀疏度较小时避免了关于变量数量的指数增长。

**验收：** 用有限集合基数定理给出精确上界，并处理 $d=0$。

### P3.2 测试生成、输入位长和执行复杂度（T11B）

**依赖：** P3.1、P2.2。

设 $p_{\max}$ 为列表最大素数。由标准素数上界，$p_{\max}=O(K\log(K+1))$。可使用筛法在关于 $K$ 的多项式时间内生成素数列表，并用模乘生成各权重。

每个测试坐标的二进制位长至多

$$1+(2s-1)(p_{\max}-1).$$

故测试集的总编码长度、确定性生成成本均为 $\operatorname{poly}(n,s,\log(d+1))$。

定义 $T_P(x),T_Q(x)$ 为精确求值成本，则总验证成本满足

$$T_{\mathrm{verify}}\le T_{\mathrm{generate}}+\sum_{x\in H}(T_P(x)+T_Q(x)+T_{\mathrm{compare}}(x))+T_{\mathrm{analysis}}.$$

**重要限制：** 程序的中间整数或有理数可能因重复平方等操作而具有指数位长。因此，不能宣称已得到关于紧凑 SLP 长度的确定性多项式位时间算法。稀疏度静态上界本身也可能很大。

**验收：** 区分测试查询数量、输入位长、生成时间、精确求值位复杂度；如果复杂度形式化尚未完成，单独标注而非宣称已验证。

### P3.3 固定通用测试集的数量下界（T12）

令 $N=(d+1)^n$，$q=\min(2s,N)$。任取 $q$ 个不同单项式。若固定测试集 $H$ 的大小小于 $q$，其求值矩阵为 $|H|\times q$，在有理数域上必有非零核向量。由此构造非零且至多 $q$ 项的多项式 $D$，满足 $D|_H=0$。

将 $D$ 的支撑分为两组，每组不超过 $s$，便得到 $D=f_P-f_Q$，其中 $P,Q\in\mathcal C_{n,d,s}$，但在 $H$ 上无法区分。

因此

$$\boxed{|H|\ge\min(2s,(d+1)^n).}$$

**适用范围：** 固定、非自适应、对整个类别通用的测试集；不自动适用于读取程序结构的白盒算法或其他查询模型。

当 $N\ge2s$ 时，得到

$$2s\le |H|\le O(s^3n\log(d+1)+s).$$

**验收：** 核向量构造、支撑拆分及反例均有严格证明。

**研究提醒：** 仅按测试数量计，直接选择基于未压缩 Kronecker 编码的几何测试点即可达到 $q$ 个点，但坐标位长可能随 $n\log(d+1)$ 指数增长。因此优化必须同时考虑测试数量与输入编码长度，不能将上述数量差距直接宣称为未解决的数学问题。

## 7. P4：端到端形式化验证器

### P4.1 程序类别与静态分析证书（T13）

**依赖：** P1.1、P1.3。

定义 `inferBounds(P)` 返回保守的单变量次数和支撑数量上界 $(d_P,s_P)$。

| 表达式 | 次数上界 | 稀疏度上界 |
|---|---:|---:|
| 常量 $c$ | 0 | 1 |
| 变量 $x_i$ | 1 | 1 |
| $A+B$ | $\max(d_A,d_B)$ | $s_A+s_B$ |
| $A-B$ | $\max(d_A,d_B)$ | $s_A+s_B$ |
| $A\times B$ | $d_A+d_B$ | $s_As_B$ |

证明

$$\operatorname{inferBounds}(P)=(d,s)\Rightarrow P\in\mathcal C_{n,d,s}.$$

对共享子表达式可用 DAG 形式进行分析。后续可优化上界，但任何优化均不得低估真实值。

**验收：** 归纳证明覆盖全部操作；对零、多次抵消、共享子表达式和重复平方进行回归测试。

### P4.2 验证算法的总正确性（T14–T15）

**依赖：** P1、P2、P3、P4.1。

```python
def verify_equivalence(P, Q, budget=None):
    # 伪代码：统一输入维度，检查语法与精确语义
    if not supported(P, Q):
        return Unknown("unsupported program model")
    d1, s1 = infer_bounds(P)
    d2, s2 = infer_bounds(Q)
    d, s = max(d1, d2), max(s1, s2, 1)
    for x in generate_hitting_set(P.input_count, d, s):
        if budget_exhausted(budget):
            return Unknown("resource limit")
        a, b = exact_eval(P, x), exact_eval(Q, x)
        if a != b:
            return NotEquivalent(x, a, b)
    return Equivalent()
```

实现时资源检查应覆盖静态分析、素数生成、单个测试点生成以及求值过程；上面仅展示主要控制流。任何异常或不完整测试都不得返回 `Equivalent`。

待证明：

- T14：生成器输出的集合与 P2.5 所定义的数学命中集一致。
- T15a：`Equivalent` ⇒ $P\equiv Q$。
- T15b：`NotEquivalent(x,a,b)` ⇒ $a=P(x)$、$b=Q(x)$ 且 $a\ne b$。
- T15c：对合法有限程序，无资源限制的抽象算法终止并返回确定结论。
- T15d：受资源限制的实现仅在完成可信证明或找到真实反例时返回确定结论；其余返回 `Unknown`。

**验收：** 小规模穷举、精确多项式展开基准及形式化总正确性定理；经验测试不替代证明。

### P4.3 机器可检查证书（T16）

**依赖：** P4.1、P4.2。

| 结论 | 证书 | 检查器责任 |
|---|---|---|
| 不等价 | 输入 $x$ 及精确输出 $a,b$ | 重算并检查 $a\ne b$ |
| 等价 | 上界证书、生成参数、完整测试记录或可验证的求值证明 | 验证上界、测试集覆盖性和每次求值相等 |
| 未知 | 失败前提或资源限制原因 | 不将其当作数学结论 |

证明

$$\operatorname{CheckEq}(P,Q,\pi)=\mathrm{true}\Rightarrow P\equiv Q,$$

$$\operatorname{CheckNeq}(P,Q,\pi)=\mathrm{true}\Rightarrow P\not\equiv Q.$$

**验收：** 检查器能拒绝错误上界、漏测测试点、伪造输出及无效反例；清楚记录可信计算基与外部求值器的角色。

## 8. P5：推进到开放研究问题

基础 P0 使用的是已知稀疏 PIT 技术，不应宣称解决了一般 PIT。其局限在于紧凑程序可能表示指数多项式支撑。例如

$$F(x)=\prod_{i=1}^n(x_i+1)$$

算术程序大小为 $O(n)$，展开后却有 $2^n$ 项。

### 8.1 扩展根问题

研究结构化算术电路（深度四的一类形式）：

$$F(x)=\sum_{i=1}^k\prod_{j=1}^m f_{ij}(x),$$

其中各因子 $f_{ij}$ 的稀疏度不超过 $s$，单变量次数不超过 $d$。

目标是在不完整展开 $F$ 的情况下，构造确定性通用命中集，并研究是否能实现关于 $n,k,m,s,d$ 的多项式规模和构造时间，以及更强的对 $\log(d+1)$ 的依赖。必须单独说明输入位长和求值成本。对不同参数限制、域和白盒/黑盒模型，应逐一对照已有深度四 PIT 结果。

### 8.2 子问题与输出

| 编号 | 子问题 | 目标输出 | 状态 |
|---|---|---|---|
| P5.1 / T17 | 乘积结构非零性 | 不展开乘积的非零性判定与组合命中方法 | 有已知基础；可先证明 |
| P5.2 / T18 | 多乘积项抵消分析 | 为指定电路子类建立非零性或抵消的结构判据 | 研究任务，尚未解决或核查创新性 |
| P5.3 / T19a | 结构保持代换 | 定义映射族并证明至少一个映射保持整体非零性 | 依赖选定模型与结构引理 |
| P5.4 / T19b | 结构化命中集 | 组合代换与低维测试，建立确定性命中定理 | 研究任务 |
| P5.5 / T19c | 复杂度 | 证明构造规模与输入编码界不依赖指数展开项数 | 研究任务 |
| P5.6 / T20 | 扩展等价性定理 | 将新命中定理代入 P1/P4，导出新类别的验证器 | 条件性目标 |

P5.1 的直接基础：多项式环为整环，因此

$$\prod_j f_j=0\iff\exists j,\ f_j=0.$$

这可以用白盒逐因子 PIT 判定乘积是否为零，但不能直接得到一个使所有非零因子同时非零的通用测试点。若需要黑盒乘积命中集，须证明额外的同时命中性质。

P5.2 的核心困难：即便所有因子都非零，不同乘积项也可能完全抵消。不能仅凭局部非零性推导整体非零性。

建议先确定一个非平凡的电路子类（例如限定顶层加法扇入、因子变量交叠或特定乘积结构），检查已有结果，明确希望改进的复杂度参数，然后将 P5.2–P5.5 写成精确数学命题。只有在这些命题得到严格证明后，才能推出 P5.6。

## 9. 可独立验收的任务清单

下表采用稳定任务编号。全部任务初始为待完成；“已知基础”仅表示数学方法已有文献背景，而非本项目已通过机械验证。

| 状态 | ID | 命题或任务 | 前置依赖 | 预计难度 |
|---|---|---|---|---|
| ☐ | T01 | 程序多项式语义一致性 | 无 | 基础 |
| ☐ | T02 | 等价性与 PIT 双向规约 | T01 | 基础 |
| ☐ | T03 | 差分支撑与次数上界 | T01 | 基础 |
| ☐ | T04 | Kronecker 编码单射与范围 | 无 | 基础 |
| ☐ | T05 | 不同素因子数量上界 | 无 | 中等 |
| ☐ | T06 | 有限素数列表分离定理 | T04, T05 | 中等 |
| ☐ | T07 | 变量代换保持非零性 | T06 | 中等 |
| ☐ | T08 | 范德蒙德矩阵可逆性 | 无 | 中等 |
| ☐ | T09 | 一元稀疏 PIT 完备性 | T08 | 中等 |
| ☐ | T10 | 多元稀疏命中集完备性 | T07, T09 | 中等 |
| ☐ | T11 | 命中集数量上界 | T06, T10 | 基础 |
| ☐ | T11B | 输入位长与生成复杂度 | T11 | 中等 |
| ☐ | T12 | 固定通用测试集数量下界 | T03, 线性代数 | 中等 |
| ☐ | T13 | 静态分析正确性 | T01 | 中等 |
| ☐ | T14 | 测试集生成器正确性 | T10, T11 | 中等 |
| ☐ | T15 | 验证器总正确性 | T02, T03, T13, T14 | 较难 |
| ☐ | T16 | 证书检查器正确性 | T15 | 较难 |
| ☐ | T17 | 乘积结构非零性及组合测试 | T10 | 中等 |
| ☐ | T18 | 特定结构下的加法抵消分析 | T17, 文献核查 | 研究级 |
| ☐ | T19a | 结构保持变量代换 | T18 | 研究级 |
| ☐ | T19b | 结构化通用命中集 | T19a | 研究级 |
| ☐ | T19c | 结构化命中集复杂度界 | T19b | 研究级 |
| ☐ | T20 | 扩展程序类别的等价性定理 | T15, T19b, T19c | 研究级 |

### 9.1 每个子任务的统一交付模板

```markdown
## TXX: 任务名称
- 数学命题：明确量词、定义和结论
- 前置假设：程序类别、域、参数范围
- 依赖任务：列出编号和所需结论
- 证明：手工证明及 Lean 形式化证明路径
- 反例测试：边界输入及违反假设的例子
- 验收：构建通过、无未声明公理或 sorry、定理陈述符合目标
- 输出接口：供上级任务调用的 theorem 名称
- 状态：待完成 / 证明中 / 已机械验证 / 存在缺口
```

### 9.2 统一完成标准（Definition of Done）

- [ ] 固定 Lean 与 mathlib 版本，并记录依赖。
- [ ] 定理的量词、假设与输出精确对应本文数学命题。
- [ ] `lake build` 成功，无 `sorry`、`admit` 或为规避证明而引入的公理；检查关键定理的公理依赖（允许明确记录的标准基础公理）。
- [ ] 依赖任务已通过验证，证明可重复构建。
- [ ] 适用时包含正例、反例及边界测试。
- [ ] 清楚区分数学证明、可执行实现、复杂度分析和经验结果。

## 10. Lean 4 项目结构建议

```text
VerifiedDifferentialTesting/
├── lakefile.toml
├── lean-toolchain
├── README.md
├── ResearchRoadmap.md
├── VerifiedDifferentialTesting.lean
├── VerifiedDifferentialTesting/
│   ├── Semantics/
│   │   ├── Syntax.lean
│   │   ├── Evaluation.lean
│   │   ├── PolynomialSemantics.lean
│   │   └── Equivalence.lean
│   ├── Algebra/
│   │   ├── Sparsity.lean
│   │   ├── Kronecker.lean
│   │   ├── PrimeSeparation.lean
│   │   ├── Substitution.lean
│   │   └── Vandermonde.lean
│   ├── HittingSet/
│   │   ├── Univariate.lean
│   │   ├── Multivariate.lean
│   │   ├── Completeness.lean
│   │   ├── UpperBound.lean
│   │   ├── EncodingComplexity.lean
│   │   └── LowerBound.lean
│   ├── Verification/
│   │   ├── StaticAnalysis.lean
│   │   ├── DifferentialTesting.lean
│   │   ├── Certificate.lean
│   │   └── Correctness.lean
│   ├── OpenProblems/
│   │   ├── ProductStructure.lean
│   │   ├── Cancellation.lean
│   │   └── StructuredHittingSet.lean
│   └── MainTheorem.lean
└── tests/
    ├── Examples.lean
    └── Regression.lean
```

### 10.1 预期核心接口

以下为设计草案，不是已编译的 Lean 源代码；具体类型、导入和数学库 API 需要实现时确定。

```lean
-- T01
-- eval_eq_polynomial_eval : 程序求值与多项式求值一致
-- T02
-- equiv_iff_polynomial_sub_eq_zero : 等价性与差分恒零等价
-- T10
-- hittingSet_complete : 有界稀疏多项式恒零 iff 全部测试为零
-- T13
-- inferBounds_sound : 静态分析不会低估上界

-- P0：预期定理签名
 theorem differential_testing_complete
    (P Q : Program n)
    (hP : IsBoundedSparse P d s)
    (hQ : IsBoundedSparse Q d s) :
    ProgramEquivalent P Q ↔
      ∀ x ∈ hittingSet n d s, eval P x = eval Q x
```

该接口需要 P1、P2 的定理作为证明前提；P3 的效率结论应以独立的复杂度定理提供。

## 11. 实验验证与里程碑

### 11.1 最小验证样例

| 样例 | 程序或条件 | 预期结果 |
|---|---|---|
| E01 | $(x+y)^2$ 与 $x^2+2xy+y^2$ | 等价 |
| E02 | $(x+y)^2$ 与 $x^2+xy+y^2$ | 不等价，存在具体反例 |
| E03 | $x-x$ 与 0 | 等价，覆盖零多项式 |
| E04 | 两个相同常量，$d=0$ | 等价 |
| E05 | $x_1-x_2$ 在唯一测试点 $(1,1)$ 上通过 | 说明任意不完备测试集不足以证明等价 |
| E06 | $\prod_i(x_i+1)$ | 验证静态稀疏上界的指数增长；作为 P5 动机 |
| E07 | 人为删减命中集或伪造证书 | 检查器拒绝不完整或错误的证书 |
| E08 | 执行预算耗尽 | 返回 Unknown，而非 Equivalent |

### 11.2 对照方法与评估指标

对照方法：小规模精确展开、完整网格、随机差分测试、所构造的确定性命中集。对照时统一有理数语义和程序规模，随机测试无反例不作为等价证明。

记录指标：测试点数量、生成时间、总输入位长、求值时间和内存、首次找到反例的查询数、证书大小、检查时间、静态上界与真实稀疏度的差距（可展开时）、`Unknown` 比例。

### 11.3 执行顺序

| 阶段 | 任务范围 | 阶段性产物 | 通过条件 |
|---|---|---|---|
| M1 | T01–T03 | 形式化程序语义 | 等价性规约通过内核检查 |
| M2 | T04–T10 | 稀疏 PIT 数学闭环 | 命中集完备性证明通过 |
| M3 | T11、T11B、T12 | 复杂度和下界 | 得到明确适用范围与复杂度界 |
| M4 | T13–T15 | 可运行验证器 | 端到端定理及边界测试通过 |
| M5 | T16 | 独立证书检查器 | 正确接受有效证书并拒绝伪造证书 |
| M6 | T17–T19c | 结构化 PIT 研究 | 锁定具体文献缺口，形成新命题、证明或反例 |
| M7 | T20 | 扩展等价性定理 | 若新命中定理成立，则完成其程序验证规约 |

```mermaid
flowchart LR
    M1[语义形式化] --> M2[稀疏 PIT 证明]
    M2 --> M3[复杂度]
    M3 --> M4[验证器]
    M4 --> M5[证书]
    M5 --> M6[结构化 PIT 研究]
    M6 --> M7[扩展等价性]
```

M1 和 M2 的基础引理可并行推进。最优先目标是完成 T01–T10，使 P0 的完备性部分形成最小证明闭环。

## 12. 参考文献与资源

以下链接为进一步文献核查入口；本次文档整理未重新联网核查最新研究进展或仓库 API。

1. Valentine Kabanets and Russell Impagliazzo, *Derandomizing Polynomial Identity Tests Means Proving Circuit Lower Bounds*. [ECCC 报告](https://eccc.weizmann.ac.il/eccc-reports/2002/TR02-055/index.html)。一般 PIT 去随机化与复杂性下界的联系。
2. Adam R. Klivans and Daniel A. Spielman, *Randomness Efficient Identity Testing of Multivariate Polynomials*, STOC 2001。稀疏 PIT 的素数压缩思想。
3. [Lean mathlib](https://github.com/leanprover-community/mathlib4)。多项式、有限集合、素数、线性代数等基础库。
4. [CSLib Frontier: SparseAllCharInterpolation](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Circuit/Arithmetic/PIT/SparseAllCharInterpolation.html)。先前讨论中识别的潜在 PIT 形式化复用入口；需核对可用性、定理假设及版本兼容性。
5. [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)。形式化开放猜想项目，供研究任务组织方式参考。

## 13. 风险、边界与结论

- P0–P4 的目标是将已知代数方法组合成可证明、可执行的程序差分验证体系；数学新颖性不能仅由形式化或重新应用 PIT 推出。
- P5 是开放研究入口，不是已经证明的结果；必须先确认具体受限电路类别和最新文献中的真实缺口。
- 一般图灵完备程序的语义等价性不可判定；本文不主张通用完备差分测试。
- 精确有理数语义不等于浮点数或固定宽度机器整数语义；迁移到真实语言时需重新证明语义规约和命中性质。
- 本路线包含数学推导与 Lean 接口设计，但尚未运行 Lean 编译器、完成证明或执行实验。

最终希望建立如下可复用的推导链：

$$\text{程序语义}\Longrightarrow\text{PIT 规约}\Longrightarrow\text{有限命中集}\Longrightarrow\text{完备差分测试}\Longrightarrow\text{机器可检查证书}.$$

当结构化 PIT 出现新的数学结果时，可替换命中集模块，并复用程序语义、等价性规约和证书检查框架，从而将局部数学突破转化为更大程序类别的等价性验证能力。
