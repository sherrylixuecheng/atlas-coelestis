# Proposition index · 命题编目与审核

The [catalogue](../../catalog/) owns the IDs, subject to the [numbering policy](../numbering.md). The three survey files below preserve the original candidate evidence. Match by parent ID and exact Lean name. Draft numbers, source suggestions and checker flags in the survey are historical.

[目录](../../catalog/)拥有正式编号，遵循[编号政策](../numbering.md)。以下三份调查文件保留原始候选证据，应按父编号和准确 Lean 名匹配。调查中的草拟编号、来源建议与检查标记均为历史记录。

首轮清查涉及 **218 条理论、430 条上游声明**。其中 QM-03.1、SM-13.1、KN-04.1 和 QI-08.1 已在目录中，本轮新增 **426 个编号**。加上原有的两个本库声明，首次合并后共有 **219 条理论、432 个子编号**。当前统计见[项目首页](../../README.zh-CN.md#evidence)。原始记录中的临时编号和来源建议仅供追溯。

The first audit covered **218 theories and 430 upstream declarations**. QM-03.1, SM-13.1, KN-04.1 and QI-08.1 already existed; **426 IDs** were added. Including the two existing local declarations, the first merge contained **219 theories and 432 sub-IDs**. See the [project homepage](../../README.zh-CN.md#evidence) for current counts. Temporary IDs and source suggestions in original records are historical evidence only.

The scientific pre-review notes (命题科学预审) are local working files in `docs/proposition-review/` and are not published. They cover the subsequent catalogue snapshot, including 12 additional anchored declarations. 预审底稿按子编号记录假设、结论与母理论范围，另附重点文献对读。

科学预审底稿存放在本地 `docs/proposition-review/`，不公开，覆盖后续目录快照及另外 12 条锚定声明。The local notes record hypotheses, conclusions and parent-theory scope by proposition ID, with focused literature comparisons.

## Upstream source census · 第三方 Lean 源码普查

Run from the repository root. The JSON records declaration locations and unmatched catalogue references. The TSV prioritizes unindexed theorems and lemmas in files already linked to at least one numbered proposition. A shared source file suggests where to look. It does not assign a parent or establish scientific relevance.

从仓库根目录运行。JSON 记录声明位置与未匹配的目录引用。TSV 优先列出已关联至少一个编号命题的文件中尚未编目的定理和引理。同文件只提示检索方向，不指定父条目，也不证明科学相关性。

```sh
python3.11 scripts/vendor_declaration_census.py --out build/vendor-declarations.json --queue build/vendor-candidates.tsv --unlinked build/vendor-unlinked.tsv --base HEAD
```

`--unlinked` lists vendored Lean files outside all catalogue `from` sources, including files with no detected declarations. Module anchors count as file links. Directory sources and FormalChem registry paths are expanded even without numbered propositions. Counts exclude declarations marked private by the scanner. An import in Lean alone is not a catalogue link.

`--unlinked` 列出所有目录 `from` 来源以外的第三方 Lean 文件，包括未检测到声明的文件。模块锚点计作文件关联；目录来源和 FormalChem 注册路径即使没有子编号也会展开。计数排除扫描器识别为 private 的声明。仅有 Lean 导入不等于目录关联。

反查清单按文件列出未被目录来源覆盖的模块。仅有定义、只做导入、测试和工具文件也可能出现。优先核对含定理的文件，并检查同名结果是否已从其他库收录。文件数不能直接换算为未收录的科学命题数。

The reverse lookup lists modules not covered by catalogue sources, including definition-only, import-only, test and utility files. Prioritize theorem-bearing files and check whether the same result is already imported elsewhere. File counts do not equal missing scientific proposition counts.

`--base` is optional. Use the revision before an upstream update to mark newly observed file, declaration kind and qualified name combinations in tracked files. Renames and moves count as new locations. A changed proof or statement under an unchanged name does not. The full scan also includes untracked vendor sources. CI runs this scan on vendor Lean changes and retains both files for seven days.

`--base` 可选，使用上游更新前的修订标记受跟踪文件中新出现的文件、声明种类与限定名组合。重命名或移动计作新位置，同名声明的证明或陈述改变则不计。完整扫描也包括未跟踪第三方源码。CI 在第三方 Lean 改动时运行扫描，保留两份文件七天。

脚本扫描 `vendor/` 下的具名 theorem、lemma 和 def。只按文件、限定名和兼容的声明种类核对有效子编号。外部 Lake 依赖和仅写在母条目上的来源不在子编号统计内。多行声明、特殊语法、宏生成和私有名可能漏识或误识。检查 JSON 的 `ambiguous` 与 `unmatched_catalog`，再看候选表。跨文件的新方向要从完整 JSON 搜索。不能用未登记声明的数量估算漏收理论数。

The script scans named theorem, lemma and def declarations under `vendor/`, matching active sub-IDs by file, qualified name and compatible kind only. External Lake dependencies and parent-only sources are excluded from proposition counts. Multiline declarations, unusual syntax, macros and private names may be missed or misidentified. Inspect JSON `ambiguous` and `unmatched_catalog` before the candidate table; search full JSON for new cross-file directions. Unindexed declaration counts cannot estimate missing theories.

**筛选顺序**　先排除技术引理、接口别名与仅供测试的实例。对其余候选核对原始定义、论文适用范围、实际声明和已有编号。明确哪些条件是输入，哪些结论由证明导出。选用正式编号后补齐来源、预审与标题记录，用 Lean 检查声明及公理，再核对网站跳转。已登记的第三方证明仍归原库，人工审核另行记录。

**Screening order.** Exclude technical lemmas, interface aliases and test-only instances first. Compare remaining original definitions, paper scope, actual declarations and existing IDs; separate input assumptions from proved conclusions. After assigning official IDs, complete source, pre-review and title records, check declarations and axioms with Lean, then site navigation. Upstream proofs remain credited upstream; record human review separately.

[特例分流与初筛记录](vendor-triage.md)说明何时独立送审、附作例子或保留为数值基准，并提供可复现的工作表。

[Special-case triage and screening records](vendor-triage.md) explain independent review, attached examples and numerical benchmarks, with a reproducible worksheet.

### 2026-12-14 · 第一批跨领域补录
First cross-field additions


| 来源库 | 这次新增的编号 | 结论范围 |
|---|---|---|
| lean_dft | DF-02.4–5、DF-03.2–4、DF-05.3–4、DF-06.3 | 格点反例、二聚体泛函与静态响应，文献筛查记录在本地 `dft-literature.md` |
| CrooksJarzynskiLean | SM-12.3、SM-13.2–3 | 分段驱动的连续时间跳跃过程 |
| crnt-lean | KN-04.2–3、KN-13.2–3 | Wegscheider 判据、正稳态、转移概率与类内收敛 |
| stoodfast-lean | TH-07.2、TH-11.2–3 | 蒸气压模型唯一性、范德瓦耳斯模型的两个压强极限 |
| BosonicLean | VR-03.2–3 | 形式 Fock 空间同类梯算符的对易性 |
| biocore-lean | FD-03.2–3 | 反应组合守恒与不可达判据 |
| PhotoLean | SF-07.2–4、SP-07.2–7 | 两步火山模型、Förster 取向因子与效率 |
| Physlib | CM-01.13–14、CM-16.4–6 | 圆轨道代数关系与谐振子轨迹性质 |
| openmaterials-ai | MR-08.2、MR-11.2 | 常数输运分布的矩与介电张量的离子增量 |

English batch summary: lean_dft adds DF-02.4–5, DF-03.2–4, DF-05.3–4 and DF-06.3 for lattice counterexamples, dimer functionals and static response (local literature notes: `dft-literature.md`). CrooksJarzynskiLean adds SM-12.3 and SM-13.2–3 for piecewise-driven continuous-time jump processes. crnt-lean adds KN-04.2–3 and KN-13.2–3 for Wegscheider criteria, positive steady states, transition probabilities and within-class convergence. stoodfast-lean adds TH-07.2 and TH-11.2–3 for vapor-pressure uniqueness and two van der Waals pressure limits. BosonicLean adds VR-03.2–3 for same-kind ladder-operator commutation in formal Fock space. biocore-lean adds FD-03.2–3 for reaction-composition conservation and unreachability criteria. PhotoLean adds SF-07.2–4 and SP-07.2–7 for two-step volcano models, Förster orientation factors and efficiency. Physlib adds CM-01.13–14 and CM-16.4–6 for circular-orbit algebra and oscillator trajectories. openmaterials-ai adds MR-08.2 and MR-11.2 for constant transport-distribution moments and ionic dielectric-tensor increments.

本批 38 条已用本地编译模块检查声明与传递公理，核对了导出链接中的源码行号。未做独立人工科学审核。下方 430 条历史调查保持原样。

All 38 declarations in this batch were checked using locally compiled modules for declarations and transitive axioms; exported source line links were checked. No independent human scientific review was performed. The historical 430-declaration survey below remains unchanged.

### 第二批 · 量子信息与相平衡
Second batch: quantum information and phase equilibria


- Lean-QIT 的 QI-11.5–7 分开记录二值可观测量的平方和分解、厄米压缩算符的证书和算符序上界。两种模型有同名定理，源码定位须区分命名空间。
- Lean-QECert 的 QI-15.2–4 分别处理非零码的系数矩阵半正定性、投影归一化和同空间恢复判据。最后一项与 QI-15.1 是相关表述。
- openmaterials-ai 的 PT-02.3–8 涵盖 Gibbs 能温度凹性、熵和焓的单调性、杠杆定则、两相化学势与相变温度。PT-02.6 和 TH-09.1 有重叠，前者还刻画相分数落入单位区间的充要条件。

English: Lean-QIT QI-11.5–7 separately record binary-observable sum-of-squares decomposition, Hermitian-contraction certificates and operator-order bounds. Distinguish namespaces for identically named theorems in two models. Lean-QECert QI-15.2–4 concern nonzero-code coefficient-matrix PSD, projection normalization and same-space recovery; the last relates to QI-15.1. openmaterials-ai PT-02.3–8 cover temperature concavity of Gibbs energy, entropy/enthalpy monotonicity, lever rules, two-phase chemical potentials and transition temperature. PT-02.6 overlaps TH-09.1 but also characterizes when phase fractions lie in the unit interval.

### 第三批 · 动力学和宇宙学
Third batch: dynamics and cosmology


| 来源 | 编号 | 科学范围 |
|---|---|---|
| FormalChem | KN-08.2–4 | Michaelis–Menten 准稳态复合物浓度的单调性、饱和上界与整段轨迹的误差估计 |
| Ripple | NE-08.3–7 | 有限状态马尔可夫链的零时刻导数、质量守恒、非负性、路径可达性与生成矩阵识别 |
| Physlib | AC-03.6–7 | 辐射与 Einstein–de Sitter 幂律模型的减速参数 |
| Lightlike | AC-05.2–5 | 流体连续性方程、真空流体指数解、正曲率静态解条件与负曲率静态尘埃解的排除 |

English: FormalChem KN-08.2–4 cover monotonicity, saturation bounds and full-trajectory error estimates for Michaelis–Menten quasi-steady complex concentrations. Ripple NE-08.3–7 cover initial derivatives, mass conservation, nonnegativity, path reachability and generator identification for finite-state Markov chains. Physlib AC-03.6–7 give deceleration parameters for radiation and Einstein–de Sitter power laws. Lightlike AC-05.2–5 cover fluid continuity, vacuum-fluid exponential solutions, positive-curvature static-solution conditions and exclusion of negative-curvature static dust solutions.

### 第四批 · 晶体学、采样与指数衰减
Fourth batch: crystallography, sampling and exponential decay


- SS-02.3–4（wallpaper-groups）分别约束保向元素的迹与阶、整个保向点群的阶。
- SS-02.5–8（crystallographic-restriction）涵盖维数与有限阶集合、正定不变型及反向整矩阵的阶。存在某个不变型不保证给定晶格实现这种对称性。
- MD-05.3–4（fqchem）补入转移核非负性及 Born 权重平稳性。收敛性仍需另证。
- NP-01.2–3（Englib）给出有限指数混合的单调性和上界，未把混合等同于单指数衰减。

English: SS-02.3–4 (wallpaper-groups) bound traces/orders of orientation-preserving elements and the full orientation-preserving point group order. SS-02.5–8 (crystallographic-restriction) cover dimensions and finite-order sets, positive-definite invariant forms and orientation-reversing integer matrix orders. Existence of an invariant form does not ensure a given lattice realizes the symmetry. MD-05.3–4 (fqchem) add transition-kernel nonnegativity and Born-weight stationarity, without convergence. NP-01.2–3 (Englib) give monotonicity and upper bounds for finite exponential mixtures, not single-exponential decay.

### 第五批 · 氢原子与化学图论
Fifth batch: hydrogen and chemical graph theory


- Physlib 的 AM-03.4–7 覆盖正则化 Runge–Lenz 对易关系、两组生成元的对易性以及抽象 Pauli 模型中负能级的简并度下界。没有证明简并度恰等于该界。
- tang-kiang-lean 的 CG-02.4–5 给出开放链递推及三角恒等式。FormalChem 的 CG-08.4 只控制树状稠合体系 ZZ 多项式右半段的系数，未解决一般单峰性。
- fqchem 的 CR-08.2 是有限矩阵指数左逆的辅助结果。
- 完整 JSON 保留明确写有 `private` 的声明，TSV 排除这些文件内部的实现细节。静态识别只检查声明所在行。

English: Physlib AM-03.4–7 cover regularized Runge–Lenz commutators, commutation of two generator families and lower bounds on negative-energy degeneracy in an abstract Pauli model, without exact degeneracy. tang-kiang-lean CG-02.4–5 give open-chain recurrences and trigonometric identities. FormalChem CG-08.4 controls only the right-half ZZ-polynomial coefficients for tree-like fused systems, not general unimodality. fqchem CR-08.2 is a finite-matrix-exponential left-inverse helper. Full JSON retains explicit private declarations, while TSV excludes these file-local implementation details; static recognition examines declaration lines only.

### 第六批 · FormalChem 的热力学、动力学与水溶液平衡
Sixth batch: FormalChem thermodynamics, kinetics and aqueous equilibria


- SM-06.3–5 区分量子刚性转子热容的正性与高温极限，以及经典转动熵的对称数修正。
- RT-09.4–6 记录 Marcus 正常区的速率单调性、交叉速率上界及取等条件。后两条依赖重组能和指前因子的混合规则。
- TH-13.3–6 记录 Wilson 模型的切平面距离零点、化学势向量的单射性，以及对共切平衡与分相的限制。结论限于正参数和内部组成。
- EG-01.5–8 记录二元酸组分分数随 pH 的变化、中间组分的极大值及简化碳酸盐模型的 Revelle 因子下界。

English: SM-06.3–5 distinguish quantum rigid-rotor heat-capacity positivity/high-temperature limits from classical rotational-entropy symmetry-number corrections. RT-09.4–6 record Marcus normal-region rate monotonicity, cross-rate bounds and equality; the latter two assume mixing rules for reorganization energies and prefactors. TH-13.3–6 concern Wilson tangent-plane-distance zeros, injectivity of chemical-potential vectors and restrictions on common-tangent equilibrium and separation, for positive parameters and interior compositions only. EG-01.5–8 give diprotic-acid fractions versus pH, the middle-fraction maximum and a simplified-carbonate Revelle-factor lower bound.

### 第七批 · FormalChem 的沉降平衡与电化学机理辨识
Seventh batch: FormalChem sedimentation equilibrium and electrochemical mechanism identification


- PS-06.3–7 记录化学势恒定、半浓度高度、沉降标高的两条单调性及零通量梯度判据。PS-06.8–9 给出定总量下的自由能差与取等条件。唯一性限于有限高度点上的严格正密度。
- EC-03.4–7 给出一对稳态电流相同、覆盖度互补且分居 1/2 两侧的参数构造及高过电位极限。EC-03.8–10 比较局部表观传递系数，前两组允许不同工作点。EC-03.11 允许任意正容差，不能据此把四个目标斜率都写成精确相等。

English: PS-06.3–7 give constant chemical potential, half-concentration height, two sedimentation-height monotonicities and zero-flux gradient criteria. PS-06.8–9 give fixed-total free-energy differences and equality; uniqueness is for strictly positive densities on finitely many height points. EC-03.4–7 construct complementary coverages on opposite sides of 1/2 with equal steady currents, plus high-overpotential limits. EC-03.8–10 compare local apparent transfer coefficients; the first two pairs permit different operating points. EC-03.11 permits any positive tolerance, not exact equality of all four target slopes.

### 第八批 · 晶体学限制与最小实现维数
Eighth batch: crystallographic restrictions and minimum realization dimensions


- SS-02.9–14（crystallographic-restriction）分别记录整矩阵的最小实现维数、有理矩阵的阶判据、行列式为 1 时的维数限制和一维特例，以及行列式为 −1 时的最小维数与有理矩阵判据。
- SS-02.15–17 比较不同维数可实现的有限阶集合，给出从奇维到下一偶维时新增的奇数无平方因子阶及一般上界。
- SS-02.18–20 列出二维、三维、四维的完整有限阶集合。这里的阶属于单个整数可逆矩阵。四维可以实现 5 阶元素，不代表每个四维晶格都有这种对称性。

English: SS-02.9–14 (crystallographic-restriction) record minimal integer-matrix realization dimensions, rational-matrix order criteria, determinant-one dimension restrictions and the 1D case, plus determinant-minus-one minimal dimensions and rational-matrix criteria. SS-02.15–17 compare realizable orders across dimensions, with newly appearing odd squarefree orders from odd to next even dimension and general bounds. SS-02.18–20 give full 2D/3D/4D finite-order sets for individual invertible integer matrices. A realizable order-five 4D element does not mean every 4D lattice has that symmetry.

### 第九批 · Ripple 的有限状态连续时间马尔可夫链
Ninth batch: Ripple finite-state continuous-time Markov chains


- NE-08.8–13 记录 Chapman–Kolmogorov 恒等式、非负时间的转移矩阵行随机性、细致平衡与平稳性的关系，以及时间反演。严格正的平稳分布保证反演后各状态的总离开速率不变。若还满足细致平衡，整个生成矩阵都不变。
- NE-08.14–17 区分停留时间的尾概率与给定时刻处于初态的概率。后者包含离开后又返回的路径。另列吸收态的转移行和对角转移概率对数的超可加性。
- NE-08.18–20 记录对称生成矩阵的转移对称性、迹为零的充要条件和非对角转移概率的短时间展开。

English: NE-08.8–13 record Chapman–Kolmogorov, row stochasticity at nonnegative times, detailed balance versus stationarity and time reversal. A strictly positive stationary distribution preserves total departure rates under reversal; detailed balance preserves the full generator. NE-08.14–17 distinguish holding-time tails from initial-state occupancy at a given time, which includes departures and returns, plus absorbing-state transition rows and superadditivity of log diagonal transition probabilities. NE-08.18–20 give symmetric-generator transition symmetry, a zero-trace criterion and short-time off-diagonal expansions.

### 第十批 · Physlib 的 Choi 矩阵、Kraus 表示与量子信道条件
Tenth batch: Physlib Choi matrices, Kraus representations and quantum-channel conditions


- QI-05.4–7 记录未归一化 Choi 矩阵的输出偏迹判据、两族算子和保迹的充分条件，以及 Choi 矩阵的两种构造。两族算子不同时，保迹条件本身不保证完全正性。
- QI-05.8–14 区分完全正性、正性与保持厄米性，分别考察复合和张量积如何保持保迹性与完全正性，并给出张量积的 Kraus 表示。
- QI-05.15–17 记录 Kadison–Schwarz 不等式及两个算子范数界。三条都要求 Φ(I) ≤ I。正映射的这条范数界限定半正定输入，完全正映射的版本允许任意输入。

English: QI-05.4–7 record unnormalized-Choi output-partial-trace criteria, trace-preserving sufficient conditions for two-family operator sums and two Choi constructions. Different operator families need not give complete positivity from trace preservation alone. QI-05.8–14 distinguish complete positivity, positivity and Hermiticity preservation, examine composition/tensor preservation of trace and complete positivity, and give tensor Kraus representations. QI-05.15–17 give Kadison–Schwarz and two operator-norm bounds, all assuming Φ(I)≤I; the positive-map norm bound restricts inputs to PSD, while the completely-positive version allows arbitrary inputs.

### 第十一批 · Physlib 的闵可夫斯基积与洛伦兹群
Eleventh batch: Physlib Minkowski products and the Lorentz group


- SR-01.4–8 给出闵可夫斯基积的时间与空间分解、自积、非退化性、只变换第一个向量时的恒等判据和度规伴随公式。非退化性要求与所有向量的积都为零，不能只检查自积。
- SR-01.9–11 分别用标准基向量两两配对、度规伴随和矩阵等式刻画洛伦兹变换。结论适用于一个时间维与任意有限个空间维。
- SR-01.12–15 记录转置与整体变号对全群成员资格的影响、到一般线性群的闭嵌入，以及实洛伦兹矩阵扩张到复数后保持的双线性形式。

English: SR-01.4–8 give time/space decomposition, self-products, nondegeneracy, an identity criterion when only the first vector transforms and metric-adjoint formulas for Minkowski products. Nondegeneracy tests against every vector, not just self-products. SR-01.9–11 characterize Lorentz transformations using basis pairings, metric adjoints and matrix identities in one time and any finite number of space dimensions. SR-01.12–15 give effects of transpose/overall sign on full-group membership, closed embedding into the general linear group and bilinear forms preserved after complexifying real Lorentz matrices.

### 第十二批 · 角动量耦合与氢样原子
Twelfth batch: angular-momentum coupling and hydrogen-like atoms


- QM-16.4–9（lean_dft）给出 3j 非零的必要条件、6j 的两种相邻列交换与前两列同时上下翻转，以及两组三元组不满足耦合条件时的消失判据。未增加 9j 结果。
- AM-02.4–8（Physlib）覆盖显式函数的连续性与平方可积性、束缚态映射的单射性、三维模型中像的实维数及内积的实值性。AM-02.7 与 AM-02.2 分别计算实线性像和复线性张成空间的维数，均未证明该构造穷尽全部本征态。
- AM-02.9–10（Physlib）给出正则径向级数在原点附近的双边界，以及原点右极限为零的径向解的级数表示。AM-02.3 的量子化结论还需要正的 κ、非零解及平方可积性。

English: QM-16.4–9 (lean_dft) give necessary nonzero-3j conditions, two adjacent-column 6j swaps and simultaneous top/bottom reversal of its first two columns, plus vanishing when two triples fail coupling conditions. No new 9j results. AM-02.4–8 (Physlib) cover continuity and square integrability of explicit functions, injectivity of bound-state maps, real image dimension in 3D and real-valued inner products. AM-02.7 and AM-02.2 compute real-linear-image versus complex-span dimensions, without completeness of eigenstates. AM-02.9–10 give two-sided near-origin regular radial-series bounds and series representation for radial solutions with zero right limit at the origin. AM-02.3 quantization additionally requires positive κ, nonzero solutions and square integrability.

### 第十三批 · lean_dft 的库仑哈密顿算符
Thirteenth batch: lean_dft Coulomb Hamiltonians


- QM-15.2–3 补齐固定中心、共同质量分子模型的两个结论。闭包的定义域为 3N 维配置空间上的 H²，能量有下界。两者与 QM-15.1 的本质自伴性各有独立源码定位。
- QM-15.4–7 记录初始动能算符的定义域包含关系、Schwartz 函数上的动能非负性、库仑型势的相对界与势算符的对称性。相对界 1/2 足以用于 Kato–Rellich 定理，未证明其最优。
- QM-15.8–10 覆盖有限个库仑型项之和的本质自伴性、闭包定义域和显式能量下界。下界不保证存在基态，也未给出不同粒子数下一致的稳定性估计。

English: QM-15.2–3 add closure domain H² on 3N-dimensional configuration space and energy lower bounds for fixed-center common-mass molecular models; these and QM-15.1 essential self-adjointness have separate source locations. QM-15.4–7 give initial kinetic-operator domain inclusions, kinetic nonnegativity on Schwartz functions, Coulomb relative bounds and potential-operator symmetry. Relative bound 1/2 suffices for Kato–Rellich without optimality. QM-15.8–10 give essential self-adjointness, closure domain and explicit energy lower bounds for finite Coulomb-type sums; no ground-state existence or particle-number-uniform stability follows.

### 第十四批 · lean_dft 的费米子约化密度矩阵
Fourteenth batch: lean_dft fermionic reduced density matrices


- MB-05.7–14 覆盖单粒子与双粒子约化密度矩阵的厄米性、单粒子占据上界、双粒子指标反对称性与迹，以及粒子–空穴矩阵 G 和双空穴矩阵 Q 的半正定性。G 的声明允许任意 Fock 向量，Q 的声明要求归一化。
- MB-05.15–23 区分实系数加权和、非负系数加权和与固定 N 的归一化系综。实系数足以保持厄米性和交换反对称性。半正定性使用非负权重，而系综收缩与迹公式使用固定粒子数假设。
- 双粒子矩阵使用有序模式对。归一化 N 粒子态及其系综的双粒子矩阵迹均为 N(N−1)，并非无序粒子对数。

English: MB-05.7–14 cover 1-/2-particle RDM Hermiticity, one-particle occupation bounds, two-particle index antisymmetry/trace and PSD of particle–hole G and two-hole Q. G permits arbitrary Fock vectors; Q requires normalization. MB-05.15–23 distinguish real-weight sums, nonnegative-weight sums and normalized fixed-N ensembles: real weights preserve Hermiticity and exchange antisymmetry, PSD needs nonnegative weights, and ensemble contraction/trace formulas need fixed N. Two-particle matrices use ordered mode pairs; normalized N-particle states and ensembles have trace N(N−1), not unordered-pair counts.

### 第十五批 · lean_dft 的 Slater 态与准自由态
Fifteenth batch: lean_dft Slater and quasifree states


- MB-04.4–8 记录 Slater 态的归一化与粒子数、单粒子投影公式、双粒子反对称乘积，以及由迹为 N 的厄米投影构造 N 粒子 Slater 态的逆向结果。库中单粒子矩阵采用 γ[i,j] = ⟨cᵢ†cⱼ⟩，对应占据轨道投影的转置。
- MB-04.9–15 区分组态权重恒等式、准自由算符的迹公式和密度矩阵条件。实参数即可给出乘积权重归一化与相应的 Wick 恒等式。若 0 ≤ γ ≤ I，则由 γ 构造的算符半正定且迹为 1，粒子数不必固定。
- MB-04.16 记录按顶点筛选场算符序列后的热 Wick 公式。要求筛选后的序列长度为偶数。

English: MB-04.4–8 record Slater normalization/particle number, one-particle projection formulas, two-particle antisymmetrized products and reconstruction of N-particle Slater states from Hermitian trace-N projections. The convention γ[i,j]=⟨cᵢ†cⱼ⟩ gives the transpose of the occupied-orbital projection. MB-04.9–15 distinguish configuration-weight identities, quasifree-operator traces and density-matrix conditions. Real parameters suffice for product-weight normalization and Wick identities; 0≤γ≤I makes the constructed operator PSD with trace one, without fixed particle number. MB-04.16 gives thermal Wick after vertex filtering, requiring even filtered length.

### 第十六批 · lean_dft 的 Hartree–Fock 变分原理与极小条件
Sixteenth batch: lean_dft Hartree–Fock variation and minimum conditions


- MF-02.3–8 记录约化密度矩阵能量公式、Slater 态能量、精确二次展开、Fock 矩阵的厄米性、一阶变分不等式及与转置投影的对易式。最后两条从全局极小性出发，未刻画一般驻点。
- MF-04.1 是全局极小点的占据–空轨道矩阵元消失定理。FormalChem 提供命题，lean_dft 提供上述范围内的证明。
- MF-08 复用 MF-02.1 的 Lieb 变分原理和 MF-02.2 的极小值存在性，不重复编号。MF-08.1–2 分别给出 N 粒子态的能量比较和带比较假设的上界。
- MF-09.2 只保证投影间的凸组合落在零与单位矩阵之间。MF-09.1 允许占据与空轨道的能量相等，故母条目只计部分覆盖。

English: MF-02.3–8 give RDM energies, Slater energies, exact quadratic expansion, Hermitian Fock matrices, first-variation inequalities and commutation with transposed projections. The last two require global minima, not arbitrary stationary points. MF-04.1 is vanishing occupied–virtual matrix elements at a global minimum; FormalChem provides the statement, lean_dft the proof in the stated scope. MF-08 reuses MF-02.1 Lieb variation and MF-02.2 minimum existence without duplicate IDs; MF-08.1–2 give N-particle energy comparison and a comparison-assumption upper bound. MF-09.2 only bounds convex combinations of projections between zero and identity. MF-09.1 permits equal occupied/virtual energies, so parent coverage is partial.

### 第十七批 · lean_dft 的有限维量子态与可观测量
Seventeenth batch: lean_dft finite-dimensional quantum states and observables


- QM-01.1–3 对应厄米矩阵诱导的对称算符、Born 权重归一化与期望值的谱展开。简并时，同一本征值对应的各基向量权重需要相加。权重和为 1 不等于从其他公设推出 Born 规则。
- QM-01.4–7 连接纯态的向量期望、投影迹公式、密度矩阵期望与方差。QM-01.8–9 分别处理已知实线性分解下的期望恒等式和非负归一化纯态分解的存在性。
- 原候选队列按已引用文件筛选，未列出此次新增来源 `QM.Finite.States`。投影测量和测量后状态另见 QA-09。

English: QM-01.1–3 give symmetric operators from Hermitian matrices, normalized Born weights and spectral expectation expansions. Degenerate eigenvalues require summing their basis weights; normalization does not derive Born from other postulates. QM-01.4–7 connect pure-vector expectations, projection traces, density expectations and variance; QM-01.8–9 concern known real-linear decompositions and existence of nonnegative normalized pure-state decompositions. The old candidate queue filtered cited files and missed the new `QM.Finite.States` source. See QA-09 for projective measurement and post-measurement states.

### 第十八批 · 从未关联模块反查量子态与统计力学
Eighteenth batch: quantum states and statistical mechanics from unlinked modules


- QM-01.10–13 来自 `QM.Finite.Qubit`，覆盖 Pauli 期望值重构、Bloch 向量长度与纯度的关系、单位球界和纯态判据。适用范围是单个量子比特。
- SM-01.3–12 来自 `QM.Finite.Gibbs`，覆盖有限维量子正则系综的谱展开、配分函数正性、Gibbs 态的迹、正定性与对易关系，以及基态投影和零温极限。基态简并时，极限为基态子空间上的等权混合。

English: QM-01.10–13 from `QM.Finite.Qubit` give Pauli expectation reconstruction, Bloch-length/purity relations, unit-ball bounds and pure-state criteria for one qubit only. SM-01.3–12 from `QM.Finite.Gibbs` give finite-dimensional canonical spectral expansions, partition positivity, Gibbs trace/positive definiteness/commutation, ground-state projections and zero-temperature limits. Degenerate ground spaces yield the equal-weight mixture.

### 第十九批 · Physlib 的不确定性关系
Nineteenth batch: Physlib uncertainty relations


- QA-01.3–8 来自 `StarAlgebra.StateUncertainty`。代数态下的两观测量不等式推广到有限族的行列式界。对称性还可使奇偶性相反的两个可观测量的协方差及括号期望消失，不能由此推出统计独立或算符对易。
- QA-01.9–11 来自 `HilbertSpace.State.VectorUncertainty`。涨落向量的 Gram 矩阵把协方差与括号期望联系起来。行列式界取等且括号矩阵非奇异时，Gram 矩阵的核维数至少是可观测量数目的一半。
- QA-01.12–16 来自 `HilbertSpace.State.DensityUncertainty`。迹公式使用底层线性映射的代数迹，不能直接解释为一般无限维迹类算符的结果。秩一密度态与向量态的对应明确要求有限维。

English: QA-01.3–8 from `StarAlgebra.StateUncertainty` extend two-observable algebraic-state inequalities to finite-family determinant bounds. Symmetry can make opposite-parity covariance and bracket expectations vanish without statistical independence or operator commutation. QA-01.9–11 from `HilbertSpace.State.VectorUncertainty` relate covariance/bracket expectations through fluctuation-vector Gram matrices; equality and a nonsingular bracket matrix imply Gram nullity at least half the observable count. QA-01.12–16 from `HilbertSpace.State.DensityUncertainty` use algebraic trace of underlying linear maps, not general infinite-dimensional trace-class results. Rank-one density/vector-state correspondence explicitly requires finite dimension.

## Reading the evidence · 怎样理解这些记录

| Evidence | What it establishes | 边界 |
|---|---|---|
| Candidate · 候选 | A source and possible parent were proposed | 候选编号不占用目录编号 |
| Indexed · 编目 | A catalogue ID identifies a declaration under a theory | 编号可供引用。父条目的覆盖程度与子命题的审核分开记录 |
| Declaration audit · 声明核验 | Lean reports the defining module, declaration kind and allowed transitive axioms in a compiled environment | 仅适用于该次运行所用的编译产物。不能替代干净重编、比较器准入或科学审核 |
| Reviewed · 人工审核 | A named reviewer checked the claim, hypotheses and scope against the scientific source | 每个子命题分别记录 `reviewed`。缺失表示待审，不能继承父条目的审核 |

Evidence-table translations: a candidate proposes a source and possible parent without reserving catalogue IDs. Indexing assigns a declaration ID under a theory; parent coverage and proposition review remain separate. A declaration audit reports defining module, kind and allowed transitive axioms in the compiled environment used for that run, without replacing a clean rebuild, comparator admission or scientific review. Human review compares claim, assumptions and scope against the scientific source; record `reviewed` separately for each proposition. Missing review means pending and cannot be inherited from the parent.

证据表补充：候选提出来源与可能的父条目；编目使目录编号对应理论下的声明；声明核验由 Lean 在编译环境报告定义模块、声明种类及允许的传递公理；人工审核由具名审核者对照科学来源核实主张、假设与范围。

An indexed theorem may be conditional, a witness, or one direction of an equivalence. `kind = "statement"` marks an explicit Prop definition under an upstream statement-only entry. It supplies no proof. Scientific review and machine checks are independent.

已编目的定理可能是条件结果、见证或等价关系的单向证明。上游仅声明条目中的 `kind = "statement"` 表示显式 Prop 定义，不提供证明。科学审核与机器检查独立。

以 [QI-04.1](../../catalog/46_QuantumInformation.toml) 为例，声明直接给出有符号的上界 S ≤ 2。绝对值形式还需要另一侧的界。PS-03.1 与 PS-04.1 只是命题定义。没有从父理论连线推断任何命题依赖。

For [QI-04.1](../../catalog/46_QuantumInformation.toml), the declaration gives the signed bound S≤2; an absolute-value version needs the opposite bound too. PS-03.1 and PS-04.1 are proposition definitions only. No proposition dependencies are inferred from parent-theory edges.

## Repeat the audit · 复核流程

Run from the project root with Python 3.11. The second command needs Lake and the surveyed modules already built. Keep the output outside the tracked catalogue.

从项目根目录使用 Python 3.11 运行。第二条命令需要 Lake 及已构建的受调查模块。输出保存在受版本控制目录之外。

```sh
python3.11 scripts/audit_propositions.py --out /tmp/atlas-review-queue.json
python3.11 scripts/audit_propositions.py --lean --out /tmp/atlas-checked-queue.json
```

第一条命令按父编号与完整 Lean 名去重，统一三份候选的字段，核对目录记录与调查时的源文件、声明类型和行号。输出中 `id` 为空表示待编目，`reviewed` 为空表示无人签署。第二条命令另查已编译模块，只有成功执行才写出 `declaration_checked = true`。升级上游后行号可能变化，需重新对照来源。编目时以当前目录为准。

The first command deduplicates by parent ID and full Lean name, normalizes fields across three candidate files and checks catalogue records against surveyed source files, kinds and line numbers. Empty `id` means unindexed; empty `reviewed` means unsigned. The second also queries compiled modules and sets `declaration_checked = true` only on successful execution. Upstream upgrades can shift lines; recheck sources. The current catalogue governs indexing.

For human review, compare the complete declaration and definitions with the source, especially quantifiers, units, model assumptions and what remains unproved. Record the reviewer and date on that proposition only. Record a prerequisite only when independently established. Preserve withdrawn IDs as tombstones. See [the contribution rules](../../CONTRIBUTING.md).

人工审核时，将完整声明及定义与来源对读，重点核对量词、单位、模型假设和未证明内容。只在该命题记录审核人与日期；先决条件必须独立核实。撤销编号保留为墓碑，详见[贡献规则](../../CONTRIBUTING.md)。

| Directions | Draft records | Theorem or lemma declarations | Proposition-valued definitions |
| --- | ---: | ---: | ---: |
| 01–20 (`directions-01-20.json`) | 185 | 185 | 0 |
| 21–40 (`directions-21-40.json`) | 180 | 180 | 0 |
| 41–55 (`directions-41-55.json`) | 65 | 63 | 2 |
| Total | 430 | 428 | 2 |

## Declaration audit

声明审核

All 430 paths and declaration lines were found in the local checkout.
Lean 4.37.0-rc2 resolved each fully qualified name in the imported compiled
environment and identified its defining module as the one recorded in the
draft. The transitive axiom check found only dependencies on
`propext`, `Quot.sound` and `Classical.choice`. The two definitions are
`SpinodalCriterion` (PS-03.1) and `NienhuisSquareLatticeScaling` (PS-04.1).
Both are recorded as statements.

本地检出找到了全部 430 个路径与声明行。Lean 4.37.0-rc2 在已导入的编译环境解析全部限定名，并确认定义模块与草稿一致。传递公理只含 `propext`、`Quot.sound` 和 `Classical.choice`。两个定义是 `SpinodalCriterion`（PS-03.1）和 `NienhuisSquareLatticeScaling`（PS-04.1），均记为声明。

This audit used existing compiled modules. It did not rebuild the imported
libraries, compare the Lean claims to original publications, or review the
fit of every declaration to its parent theory. Lean verifies the formal
claims in the specified environment. Admission requires a separate review of
whether those claims express the intended theories under the stated assumptions.

本次审核使用已有编译模块，未重建导入库、未将 Lean 主张与原始论文对读，也未审核每条声明与父理论的匹配。Lean 核实指定环境中的形式化主张；准入还需另审其是否在所列假设下表达了目标理论。

## Source mapping · 来源定位

The catalogue uses library-relative `file` paths for declarations inside directory sources. QI-01, QI-05 and BS-01 retain their original anchored sources and also name the enclosing module for sibling propositions. AC-14.2 uses the separate BigBang module. The six historical parent notes in the first survey were outside the 430 declaration records and require separate follow-up.

目录对目录来源中的声明使用库内相对 `file` 路径。QI-01、QI-05、BS-01 保留原锚定来源，并为同模块其他命题注明模块；AC-14.2 使用单独的 BigBang 模块。首份调查中的六条历史父备注不在 430 条声明内，须单独跟进。

## Scope checks

范围核对

- **DF-09.** The Slater-family declaration bounds single-spin exchange by
  a factor of at most 1.20 times the polarized LDA constant. Its companion
  declaration supplies the tighter constant 1.1991668.
- **QD-08.** `globalStepError` gives an error bound that grows linearly in
  the number of repeated contractive steps. Both the approximate and exact
  steps are assumed contractive.
- **EC-03 and EC-06.** The two Tafel declarations cover four specified
  apparent transfer coefficients and a constructed Volmer–Heyrovsky
  pair. The Nernst–Planck declaration supplies a unit-cell non-vacuity
  witness for the separate general equilibrium statement.
- **AC-11.1 and AC-14.2.** The Schwarzschild interior declaration gives a
  geometric compactness equivalence. Its companion lemma connects it to
  central pressure. The FLRW declaration bounds the time elapsed from a
  specified interval endpoint under the second Friedmann equation and
  explicit expansion and energy assumptions.


范围核对：DF-09 的 Slater 族声明把单自旋交换控制在极化 LDA 常数的至多 1.20 倍，配套声明给出更紧的 1.1991668。QD-08 的 `globalStepError` 随重复收缩步数线性增长，近似与精确步骤都假设收缩。EC-03/EC-06 的两条 Tafel 声明覆盖四个指定表观传递系数和构造的 Volmer–Heyrovsky 对；Nernst–Planck 声明给单元格非空见证，另有一般平衡声明。AC-11.1 的 Schwarzschild 内部声明给几何紧致度等价，配套引理连接中心压强；AC-14.2 的 FLRW 声明在第二 Friedmann 方程、显式膨胀及能量假设下，界定从指定区间端点经过的时间。