# atlas-coelestis 交接任务：205 条总说明

原始交接基于 `6b420387`，起草者 Claude Opus 5.6。

## 当前源码与核验范围

[总表](table.md)列出 187 套草稿在本库的实际路径。其中 174 套采用交接稿，GR-32 和 PP-06 只提取新增部分。其余 13 套优先保留本地实现，未采纳的独有结论仍需逐项复核。三棵树中的 `HandoffDraftAssembly.lean` 是独立核验入口，不加入默认根构建。目录中的 `draft_modules` 只记录待核验源码，不改变覆盖范围或作者登记。

本节以下保留交接时的评估。组别笔记、旧路径和原待验证目标对应[原始交接 2e24574e](https://github.com/sherrylixuecheng/atlas-coelestis/tree/2e24574eb9ae601e8c3b67ee1928b8e43d252d7b/docs/zhilong-handoff-205)。原稿的 `lean/` 目录不再重复存放。

## 交接时的状态

- 205 个 ID 都已处理，逐条见 [table.md](table.md)。
- 每条都有可读的中文证明、反例或核对。各组检验脚本已重跑通过，数值检验不代替证明。
- 证明由另一轮复核逐条读过，关键步骤手算核对，记录在 [review-notes.md](review-notes.md)。起草和复核都由同一模型完成，不能代替人工审阅。
- Lean 草稿 187 组（证明、陈述、测试各一份，共 561 个文件），覆盖 190 个 ID。**全部没有构建**，也没有逐行核对，很多只覆盖纸面证明的一部分。
- 没有 Lean 草稿的 15 个 ID：CR-07、DF-12、SM-21、SM-28、KN-12、VR-03、EL-05、EL-08、EL-16、QF-10、QF-12、QF-15、QF-88、PP-16、AM-02。
- 标“新证明”指在仓库里没有搜到，不表示数学上是新结果。没有核对的文献都写明“未核对”。
- 查重范围是本仓库、vendor 和锁定版 Mathlib。交接文档要求的“线上 Lean 实现”没有系统检索。
- 交接文档说有 26 条“本地已有工作”，含未提交的改动。我们只有公开的 main，看不到这些改动，可能有重复，要由维护者对照。
- 草稿与仓库现有文件没有路径冲突，声明名没有重复。有 42 行超过 100 字符，并入前要折行。G05 的草稿用 `import Mathlib`，并入前要改成具体模块。

## 原命题的一般形式仍未证明

| ID | 没有做到的部分 |
|---|---|
| QM-14 | 一般 HVZ 定理 |
| CR-10 | 相互作用体系的广延性与连通图定理 |
| DF-13 | 连续氖模型的输入条件 |
| QF-14、QF-15 | 四维 OS 重构；Wightman 标量场的原定理 |
| AC-12 | 流形上的完整 BGV 定理 |
| PL-16 | 非线性 Landau 阻尼 |
| NE-22 | 非平凡初值解的存在性 |
| PS-04 | 自回避行走的标度猜想（只有数值界和推论） |
| AM-02 | 所依赖的三项分析事实：H² 自伴、H² 嵌入、球谐完备 |
| QI-14、QI-56、SS-48 | 2×3 的 PPT；Singer 码比较；Bieberbach 第二、第三定理 |
| NR-04、CM-21、CM-23 | 系数拟合；一般辛流形；一般作用角坐标 |

其余条目的较小缺口在总表“剩余缺口”一列。

## 建议修改的目录说明

没有发现已形式化的声明为假。下面都是说明文字、登记或条目名的问题。

**内容有误或容易误导**
- CP-57：d=1 的见证违反的是 1/g 可积，不是所删的条件。可换成 d=3、β=β_c/2。
- CP-10：自由能对外场为偶函数时，CP-10.3 两边恒为 0。
- QF-06：QF-06.3 的零动量条件迫使关联函数为常数，条目名偏大。
- CE-10：f(1)≠0（含均匀入口）时，一致收敛到入口剖面不可能，不应列为待办。
- CD-15：重叠非零的假设只有两点网格需要。
- CG-18：说反例“in Lean”，测试并没有证明 1 不是能级。
- EC-01：漏了细致平衡前提。SP-10：应为“极弱”发射。IC-12：论文正文没有逐规则的表。
- EM-08：须补“所有保粒子数方向两侧可变分”。DF-06：“needed”过强。
- AC-14：ρ>0 不足以使年龄界严格。DD-04：还需要 N′/N 不趋零。
- MR-08：低温极限只需 Σ 在 μ 处连续且不为零，不需要 C¹。
- DD-15：Lean 等式对任意质量差精确。MK-11：tanh 驻波不是该约化律的实例。
- EL-39：注释的反例须两个初始位移都非零。
- EL-42：上游 `ReconfigurableD4h.lean` 第 33 行注释写 −16γ³，定理是 +16γ³。
- VR-04：新旧限制的写法容易误读。RT-10：对 BEP 是否覆盖前后矛盾。CR-10：“the entry name is not proved”针对的是旧标题。
- NE-06：提到的 NE-30 已撤销。

**说明过时或漏登记**
- EA-22、EA-42：盘上积分已在 `HertzBoussinesqPolarReduction.lean` 证完，没有登记。
- PP-15：建议登记 `TwoHiggsDoublet.forall_reduced_exists_not_potentialIsStable`。
- QI-19：支撑相容的非满秩情形上游已有。SS-01：physlib 已有相位判据。
- KN-14：非弱可逆的核上游已证。KN-17：`physical_order` 是 KN-17.1 的推论。
- SY-02、SY-13、VR-03、VR-05、GR-03、GR-10、RQ-03、QA-09、AM-47：所列缺口已全部或部分覆盖。

## 建议的构建顺序

先构建纯代数、依赖少的草稿，例如 AM-59、AM-53、PP-18、PP-01、EL-39、QF-06、QF-18、QF-50。预计最难通过的是 CM-17、GR-18、NE-22、AM-22、NP-02、PS-47、QI-16。各组文档的“构建时重点看”标了可能要改的位置。

## 文件

- [table.md](table.md)：每个 ID 一行，含交接文档要求的七项。
- `proofs/B01.md`（首批 5 条）、`proofs/G01.md` 至 `G12.md`：证明全文。
- `checks/`：对应的检验脚本，需要 numpy、scipy、sympy、mpmath，数值部分不能代替证明。
- [supplementary-leads.md](supplementary-leads.md)：22 个补充文件的核对。
- 现行入口见[证明](../../Coelestis/HandoffDraftAssembly.lean)、[陈述](../../CoelestisStatements/HandoffDraftAssembly.lean)和[测试](../../CoelestisTest/HandoffDraftAssembly.lean)。
