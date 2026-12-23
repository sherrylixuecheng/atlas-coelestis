# Scientific literature admission · 科学文献命题准入标准

[中文](#zh) · [English](#en)

<a id="en"></a>

Atlas starts from the chemistry, physics (including quantum computing) and materials-science literature and selects scientific propositions that can be stated precisely and checked item by item. This standard is used for choosing topics and for the scientific pre-review. Candidate leads, scientific review, Lean formalization and catalogue registration are handled separately. See [provenance and attribution](../docs/provenance.md) and the [project rules](../AGENTS.md).

## Admission criteria

1. **Domain.** Name the physical quantity, chemical object, material property or quantum information task the proposition concerns, and its scientific significance. General mathematical tools, programming techniques and examples that only carry a discipline's name cannot enter as a scientific theory on their own.
2. **Source.** Locate the original paper, monograph or authoritative review, and record verifiable information: authors, year, title, and DOI, ISBN or arXiv version. Trace the original result first. Lean libraries, web summaries and search results can provide leads but do not replace checking the cited work.
3. **Statement.** Write in words and formulas a specific conclusion with a definite meaning, stating the quantifiers, objects, parameters and equality conditions. Distinguish proved mathematical results, model assumptions, empirical laws and numerical observations. When no definite proposition can be extracted, record the gap and do not admit it for now.
4. **Assumptions and scope.** List the model, boundary and initial conditions, applicable parameters, units and normalization, order of approximation and exclusions. Mark which relations are inputs and which follow from the conclusion. Do not write the conclusion to be proved into a definition or hypothesis and then claim the original theory is proved.
5. **Novelty and overlap.** Check `catalog/`, `vendor/`, `docs/imports.md`, `docs/generated/census.md` and the relevant Mathlib declarations, comparing definitions, assumptions and conclusions. An equivalent result reuses the existing ID and adds the source; special cases, generalizations and approximations must state the exact relation. Only a newly added, independently checkable conclusion is called an extension.
6. **Traceability.** Record the version of the work and the page, section, equation or theorem number, with a note on how the proposition corresponds to the original text. Record the extra conditions a derivation needs, the differences and the evidence still missing. Check for corrections, retractions and later versions. Where a correction applies, check the affected formulas and conclusions, and keep the old version and the reasons for the ruling. Defer while the source or its applicability is unverified. Keep the human ruling and its reasons; a passing script or a model's judgement does not replace scientific review.

## Candidate types

The classification describes the scientific content; one proposition can have several of these characters.

| Type | When selecting, state |
|---|---|
| Law or theorem | Which definite relation holds under which model and conditions |
| Criterion | Necessary, sufficient or necessary-and-sufficient conditions, and whether each direction holds |
| Bound or identity | The object bounded, the direction, the constants and the equality conditions |
| Existence or uniqueness | The solution space, the boundary conditions and the scope of uniqueness |
| Evolution or conservation | The evolution rule, the conserved quantities and the time range of validity |
| Model correspondence | The map between the two formulations and the quantities it preserves |
| Approximation or limit | The limiting parameter, the mode of convergence or error bound, and the conditions of validity |
| Counterexample or limitation | The claim refuted, the conditions satisfied and the explicit counterexample |

## Independent assessments

Scientific review judges how far the literature supports the claim, its physical or chemical interpretation, and its scope. Lean readiness is checked separately: definitions, existing libraries, dependencies, axioms and the hard steps of the proof. A proposition that is scientifically clear but lacks Lean tools for now may stay a candidate, with the blocker noted. A successful compilation does not show that the proposition is faithful to the paper. The formal catalogue status is registered under the project rules; `proved` does not mean the human scientific review is complete.

Each candidate records the literature locator, the proposition and its assumptions, existing IDs and differences, the scientific judgement, Lean readiness and the items still to check. When a person decides to admit, defer or exclude, record the reviewer, date, reasons and evidence. If unreviewed, say truthfully that review is pending. An exclusion states its reason, for example equivalence to an existing proposition, being only an auxiliary lemma, being only an empirical fit, or the source not supporting the stated conclusion. Keep a traceable record to avoid screening the same item twice. The formal `reviewed` field is filled only by the person who actually completed the review, under the project rules.

The following template can be copied for a manual check. Bibliographic search results only provide leads; every judgement must be filled in by a person.

```markdown
### Candidate name
- Domain and type
- Work and version (authors, year, title, DOI/ISBN/arXiv)
- Locator in the source (page, section, equation or theorem number)
- Proposition and quantifiers
- Assumptions, units, boundaries and exclusions
- Correspondence with the source and additional derivation
- Existing IDs and equivalence, special case, generalization or difference
- Scientific judgement and items to check
- Lean readiness and obstacles
- Human decision, reviewer, date and reasons
```

## Example: the Debye screening length

The literature lead is the [multiple-decay-length extension of Debye–Hückel theory](https://pubs.rsc.org/en/content/articlelanding/2020/cp/d0cp02742a) (2020, DOI `10.1039/D0CP02742A`). Its abstract states that the classical model gives a decaying term proportional to $\exp(-\kappa_D r)/r$. The formulas below are derived directly from the stated model; the abstract alone does not establish that the paper proves every detail.

Start the overlap check from [PL-02](../catalog/45_Plasma.toml). Let finitely many ionic species have molar concentrations $c_i\ge0$ and valences $z_i$, with $\sum_i z_i c_i=0$. Take positive $T,k_B,N_A,e,\varepsilon$ and ionic strength $I=\frac12\sum_i z_i^2c_i>0$. In a model with uniform permittivity and Boltzmann distributions, the mobile charge density is

$$\rho(\psi)=N_A e\sum_i z_i c_i\exp\!\left(-\frac{z_i e\psi}{k_BT}\right).$$

Direct differentiation gives $\rho(0)=0$ and $\rho'(0)=-2N_Ae^2I/(k_BT)$. The linearized equation $\Delta\psi=-\rho'(0)\psi/\varepsilon$ gives $\lambda_D^2=\varepsilon k_BT/(2N_Ae^2I)$. The linearization and the Boltzmann distribution are model inputs here; their experimental applicability needs separate assessment.

The catalogue lists the Debye and Hückel works and later reviews; the exact location of the formulas in the original works and the conversion of notation still need checking. `PL-02.2` and `PL-02.3` already point to the relevant derivative and length declarations, and `PL-02.4` treats the planar exponential solution. The three-dimensional point-charge solution and radial uniqueness are in [PL-24](../Coelestis/Plasma/DebyeYukawa.lean). When reviewing, compare these scopes first, so as not to treat the planar solution as a three-dimensional result or extend conclusions of the linear model to the nonlinear equation. This example illustrates the screening process and is not a new human review record.

---

<a id="zh"></a>

## 中文说明：科学文献命题准入标准

Atlas 从化学、物理（含量子计算）和材料科学文献出发，选择能够明确陈述并逐项核查的科学命题。此标准用于选题和科学预审。候选线索、科学审核、Lean 形式化及目录登记分别处理。见[来源与署名](../docs/provenance.md)和[项目规则](../AGENTS.md)。

### 六项硬门槛 · Admission criteria

1. **学科归属（domain）**　指出命题对应的物理量、化学对象、材料性质或量子信息任务及其科学意义。通用数学工具、编程技巧和仅有学科名称的例子不能单独作为科学理论入选。
2. **文献来源（source）**　定位原始论文、专著或权威综述，记录作者、年份、标题、DOI、ISBN 或 arXiv 版本等可核验信息。优先追溯原始结果。Lean 库、网页摘要与搜索结果可以提供线索，不能替代对所引文献的核查。
3. **命题可陈述（statement）**　用文字和公式写出含义明确的具体结论，明确量词、对象、参数与等号条件。区分已证明的数学结果、模型假设、经验规律和数值观察。无法提取确定命题时记录缺口，暂不准入。
4. **假设与范围（assumptions and scope）**　列出模型、边界与初始条件、适用参数、单位和归一化、近似阶数及排除范围。标出哪些关系作为输入，哪些由结论推出。不能把待证结论写进定义或假设后宣称已证原理论。
5. **科学增量与去重（novelty and overlap）**　核对 `catalog/`、`vendor/`、`docs/imports.md`、`docs/generated/census.md` 及相关 Mathlib 声明，比较定义、假设和结论。等价结果复用已有编号并补来源；特例、推广和近似须说明具体关系。只有新增可独立核查的结论才称为拓展（extension）。
6. **证据可复核（traceability）**　记录文献版本和页码、章节、公式或定理号，附命题与原文的对应说明。记录推导所需的附加条件、差异与尚缺证据。检查更正、撤稿及后续版本。涉及更正时核对受影响的公式和结论，保留旧版本及裁定理由。来源或适用性未核实时暂缓。保留人工裁定及理由，不以脚本通过或模型判断代替科学审核。

### 八类候选 · Candidate types

分类用于说明科学内容，一条命题可具有多种性质。

| 类型 | 选取时应说明 |
|---|---|
| 定律或定理（law / theorem） | 在何种模型和条件下得到何种确定关系 |
| 判据（criterion） | 必要、充分或充要条件，各方向是否成立 |
| 界与恒等式（bound / identity） | 界的对象、方向、常数及取等条件 |
| 存在与唯一性（existence / uniqueness） | 解的空间、边界条件及唯一性的范围 |
| 演化与守恒（evolution / conservation） | 演化规则、守恒量及适用时间范围 |
| 模型对应（model correspondence） | 两种表述之间的映射及其保持的量 |
| 近似与极限（approximation / limit） | 极限参数、收敛方式或误差界，以及有效条件 |
| 反例与边界（counterexample / limitation） | 被否定的主张、满足的条件与明确反例 |

### 分开判断科学与形式化 · Independent assessments

科学审核判断文献支持程度、物理或化学解释和范围。Lean 准备度另行检查定义、现有库、依赖、公理与证明难点。科学上明确但暂缺 Lean 工具的命题可以保留为候选，注明阻碍。编译通过也不能证明命题忠实于论文。正式目录状态按项目规则登记，`proved` 不代表已完成人工科学审核。

每条候选记录文献定位、命题及假设、现有编号与差异、科学判断、Lean 准备情况、待核事项。人工决定收录、暂缓或排除时记录审阅者、日期、理由与证据。未审阅时如实注明待审。排除应写明原因，例如与已有命题等价、仅为辅助引理、仅有经验拟合或原文无法支持所写结论。保留可追溯记录，避免重复筛选。正式 `reviewed` 字段仅由实际完成审核者按项目规则填写。

人工核对时可复制以下模板。书目检索结果只提供线索，所有判断均需人工填写。

```markdown
### 候选名称
- 学科与类型
- 文献与版本（作者、年份、标题、DOI/ISBN/arXiv）
- 原文定位（页码、章节、公式或定理号）
- 命题与量词
- 假设、单位、边界及排除范围
- 原文对应与附加推导
- 已有编号及等价、特例、推广或差异
- 科学判断与待核事项
- Lean 准备度与障碍
- 人工决定、审阅者、日期与理由
```

### 示例 · Debye 屏蔽长度

文献线索为 [Debye–Hückel 理论的多衰减长度扩展](https://pubs.rsc.org/en/content/articlelanding/2020/cp/d0cp02742a)（2020，DOI `10.1039/D0CP02742A`）。其摘要说明经典模型给出与 $\exp(-\kappa_D r)/r$ 成比例的衰减项。下述公式由所列模型直接推导，不能据摘要认定原文已证明全部细节。

以 [PL-02](../catalog/45_Plasma.toml) 为去重起点。设有限离子种类的摩尔浓度为 $c_i\ge0$，价数为 $z_i$，满足 $\sum_i z_i c_i=0$。取正的 $T,k_B,N_A,e,\varepsilon$，离子强度 $I=\frac12\sum_i z_i^2c_i>0$。在均匀介电常数和 Boltzmann 分布模型下，移动电荷密度为

$$\rho(\psi)=N_A e\sum_i z_i c_i\exp\!\left(-\frac{z_i e\psi}{k_BT}\right).$$

直接求导得 $\rho(0)=0$，$\rho'(0)=-2N_Ae^2I/(k_BT)$。由线性化方程 $\Delta\psi=-\rho'(0)\psi/\varepsilon$ 得 $\lambda_D^2=\varepsilon k_BT/(2N_Ae^2I)$。这里的线性化及 Boltzmann 分布是模型输入，其实验适用性需要另行评估。

目录列出 Debye、Hückel 的文献和后续综述，原始文献的具体公式位置与符号换算仍须核对。`PL-02.2`、`PL-02.3` 已指向相关导数与长度声明，`PL-02.4` 处理平面指数解。三维点电荷解及径向唯一性另见 [PL-24](../Coelestis/Plasma/DebyeYukawa.lean)。复核时先比对这些范围，避免把平面解当作三维结果，或把线性模型结论扩展到非线性方程。此示例说明筛选过程，不构成新的人工审核记录。
