# Scientific scope · 物质科学命题审查

[中文](#zh) · [English](#en)

<a id="en"></a>

Use this before writing a statement, when assembling drafts and during read-only P2 review.
For a review, return the findings in the conversation unless asked to edit records.

## Read from the declaration outward

1. Locate the exact ID, declaration, namespace, source path and current line. Read section variables,
   definitions, typeclass constraints and imported lemmas. Compare the actual quantifiers, domains
   and inequalities to the bilingual proposition title **first**. Separately compare the union of
   registered results with the parent theory. An accurate title can live under a partial parent.
2. Write one sentence of the form “Given …, for every … there exists … such that …”.
   Identify inputs that already assume existence, convergence, regularity, minimization, uniqueness
   or a spectral gap. Check whether the main step was assumed or defined into existence.
   Distinguish a necessary condition from a sufficient one, a bound from attainment, and an
   identity under a model from derivation of that model.
3. Test the physics. Specify units, constants, signs, normalization, boundary conditions, dimension,
   real/complex conventions and limiting regime where relevant. Check zero denominators, empty
   index sets, degenerate spectra and conjugation. A physically necessary domain restriction may
   be algebraically unused because Lean totalizes division. Explain it rather than deleting it.
4. Compare with the actual source theorem and amendments when available. Bibliographic metadata
   verifies identity only. Mark unread originals explicitly. Keep the same strength in Chinese and
   English (correlation energy = 关联能). A gap in Atlas is not evidence of an open research problem.
   Trace the proof or independently derive the claim under the same hypotheses. For assemblies,
   check that each output supplies the next input. A forward overlap product approaching
   exp(+iθ) needs conjugation to match a holonomy defined as exp(−iθ). This refutes direct
   identification for general θ, while both component formulas can hold.
   Report the exact claim, evidence checked, and whether it applies directly, requires a bridge,
   or remains unresolved. An example or an unsuccessful counterexample search cannot prove it.
5. Then choose a joint witness and an independent known value. Try breaking a critical premise on paper.
   For commutators expand both orders and test a complex off-diagonal matrix where conjugation matters.
   A singleton witness may establish consistency without realizing the physical system. Say so.

   A counterexample must satisfy every original hypothesis and falsify the conclusion.
   Dropping a premise tests a stronger claim. A failed helper only rules out that route.

## Calibration from Atlas

- **DF-16.1** takes minimizing states at fixed density as input. The lattice coupling integral
  gives the functional difference. To claim the ACFD formula one still needs the link to
  frequency-dependent density response. A nearby response theorem alone cannot supply it.
- **DF-11** distinguishes the convex envelope from interpolation between adjacent particle
  sectors. At energies (0, 2, 0), mixing sectors 0 and 2 gives 0 at mean 1, below 2.
  Check the supporting-line hypothesis across all sectors before claiming adjacency.
- **PL-16** retain the torus, small-data, regularity and uniqueness-class restrictions of the
  ported theorem. A successful dependency build does not broaden the result.

If available in this checkout, see `docs/proposition-review/scope/dft.md` for additional DFT examples.
Report each finding as ID + declaration and location, exact supported claim, missing implication
or counterexample, source actually checked, smallest proposed correction, and checks still pending.

---

<a id="zh"></a>

## 审查物质科学命题的范围

起草陈述前、整合草稿时和只读 P2 审查时都应逐项核对。除非要求修改记录，审查结果直接在对话中报告。

### 从 Lean 声明读回科学问题

1. 找出准确编号、声明、命名空间、路径和当前行号。读节变量、定义、类型类约束和导入的引理。先用实际量词、定义域和不等式核对双语标题，再比较所有登记结果合起来是否覆盖母理论。标题准确的命题也可能只覆盖母理论的一部分。
2. 用一句“给定……，对每个……，存在……使得……”重述结论。标出已作为输入的存在性、收敛性、正则性、极小性、唯一性或谱隙。检查关键步骤是否被直接假定，或写进了定义。区分必要与充分、下界与取到下界、模型内的恒等式与模型本身的推导。
3. 按问题核查单位、常数、符号、归一化、边界条件、维数、实复数约定和极限。排查分母为零、指标集为空、谱简并和复共轭。Lean 对零分母也给出除法取值，物理上必要的限制有时不会出现在代数推导中。解释原因，不要直接删去。
4. 先核对原文定理和勘误。书目信息只能确认文献身份，没读原文时要说明。中英文结论强度须一致，例如 correlation energy 译为关联能。Atlas 暂缺某项证明不足以说明它是开放问题。
   先沿原证明核实推导，或在相同假设下独立推导。组装时逐项核对前一步的输出能否作为下一步的输入。例如正向重叠乘积趋于 exp(+iθ)，而几何相位约定为 exp(−iθ)，两者须经复共轭衔接。直接等同在一般情形下不成立，两条公式本身仍可能都正确。
   交接时说明精确命题、已核对的依据，以及可直接使用、需补桥接或尚未确认。正例和未找到反例都不能证明全称命题。
5. 再给出同时满足全部假设的例子和独立可知的数值。试着在纸上移去关键前提。检验对易子时把两个乘法次序都展开，选用复共轭会改变结果的非对角矩阵。单点例子若只证明相容性而未实现物理系统，要明确说明。
   反例必须满足原命题的全部前提并否定结论。去掉前提检验的是加强版。辅助引理被推翻只说明该推导路径受阻。


### 三个校准例子

- **DF-16.1** 把固定密度下的极小化态作为输入。格点耦合积分给出泛函差。要得到 ACFD 公式，还需证明它与频率依赖密度响应的联系。相近的响应定理本身不够。
- **DF-11** 区分凸包络与相邻粒子数扇区间插值。能量为 (0, 2, 0) 时，混合扇区 0 和 2 可在平均粒子数为 1 时得到能量 0，低于 2。声称只需相邻扇区前，应对全部扇区检查支撑线条件。
- **PL-16** 保留移植定理对环面、小初值、正则性和唯一性类别的限制。依赖构建成功不改变科学范围。

若本地有 `docs/proposition-review/scope/dft.md`，可查阅更多密度泛函理论示例。每项发现列出编号、声明及位置、确切结论、缺失的蕴含或反例、实际核对的来源、最小修正建议和待做的检查。
