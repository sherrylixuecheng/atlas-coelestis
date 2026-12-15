# 材料科学待入库理论草案

这份文件把[材料科学候选审阅表](candidate-audit-materials.md)中的命题改写成 Atlas 可以继续独立形式化的理论草案。每一项都需要重新建立定义、假设、非空测试和 Lean 证明。这里的 `inspired by` 只表示选题和问题意识来自对应仓库，保留固定提交作为来源定位；不复制其源码，也不把上游结论当作 Atlas 已有证明。

候选的来源许可在审阅表中有不同状态，空值或 `NOASSERTION` 不能直接推断出授权。候选进入本文件只表示它值得由 Atlas 独立重写。正式入库时仍需完成命题去重、科学审阅、Lean 构建和比较器检查，再分配永久目录编号。

## 优先准备的理论

### 1. 三维 Coulomb jellium 的 BCC 结晶下界

**Theory.** 在有限周期胞、固定粒子数和中性背景的离散 Coulomb 模型中，定义 BCC 构型的单位胞能量，并证明它在所选 Bravais/BCC 候选类中的能量下界或最优性。先把“候选类中的最优”与“所有三维构型的全局最优”分开。

**Assumptions.** 明确周期边界、背景电荷、能量正则化、胞大小、粒子排列和允许的平移/旋转等价关系。所有有限和、距离零点和归一化都要在定义中出现。

**Scope.** 该理论不自动推出无限体极限、一般 Wigner 晶体结论或实验材料的基态结构。证书所依赖的数值不等式需要逐项重建。

**Overlap.** 与交替一维 Coulomb 链候选不同，也不等同于目录中已有的一维模型。需要检查与 `MB-17` 的 Coulomb 稳定性以及晶体结构方向的关系，不能把稳定性下界当作结晶最优性。

**Inspired by.** [ChaseCrawff/bcc-sharp @ 6c491ca](https://github.com/ChaseCrawff/bcc-sharp/tree/6c491ca40379a2ac5db11ce63fa123b35f8efca7)。

### 2. Eliashberg 有限核的临界温度界

**Theory.** 对有限 Matsubara 频率核和明确的声子谱参数，定义线性化 Eliashberg 算子，给出最大特征值与临界温度之间的条件性界。

**Assumptions.** 规定核的对称性、正性、截断频率、耦合常数、库仑赝势和温度单位。需要说明临界温度是有限核模型的谱阈值，还是由连续理论导出的物理温度。

**Scope.** 不声称得到了完整 Eliashberg 方程的连续极限、真实材料的 $T_c$ 或实验预测。若只证明有限矩阵的 Perron 型界，应在标题中保留“有限核”。

**Overlap.** `CD-05` 和 `CD-06` 已覆盖 Cooper/BCS 的有限模型，新的理论应记录为 Eliashberg 层次的延伸，避免重复 BCS 弱耦合结论。

**Inspired by.** [davrens101/eliashberg-tc-bounds @ e3e8245](https://github.com/davrens101/eliashberg-tc-bounds/tree/e3e8245fa88c35f79bf0d2763413be076bd28c8f)。

### 3. 周期椭圆算子的 generic no-flat-band 结论

**Theory.** 对一族具有明确周期性、正则性和参数依赖的椭圆算子，形式化“平带参数集合在适当拓扑或测度意义下是例外集”的有限版本。优先从有限维 Bloch 矩阵族开始，再讨论算子族。

**Assumptions.** 写明参数空间、周期胞、椭圆性、解析或光滑依赖、能带的定义以及“generic”的精确定义。不能从有限个算例直接推出一般谱命题。

**Scope.** 不覆盖所有周期算子、退化交叉或无限维谱的连续性问题。仅证明某个具体参数族时，理论名称必须带上该族。

**Overlap.** 与 `CD-03`、`ES-07` 和 Bloch 相关导入存在接口关系，但目标是 no-flat-band 的一般性命题，不能把已有 Bloch 分解误写成该结论。

**Inspired by.** [zhongganpage/lean-formalization-generic-no-flat-band-conjecture @ 99acb69](https://github.com/zhongganpage/lean-formalization-generic-no-flat-band-conjecture/tree/99acb699f55121f688a3d9727d39c4f1723b4a83)。

### 4. 各向异性 arctan 平带的临界局域化

**Theory.** 在明确的各向异性紧束缚模型中，定义 arctan 型跳跃或色散参数，证明平方可和阈值与紧致局域态、平带或临界局域化之间的条件性关系。

**Assumptions.** 给出晶格、跳跃矩阵、边界条件、局域态的支撑、参数范围以及 ℓ² 范数的具体定义。必须分别验证支撑内和支撑外的本征方程。

**Scope.** 不把有限支撑的本征态直接解释为无限晶格中的完整平带，也不自动推出拓扑不变量。

**Overlap.** 与材料筛查中 35 站点 compact-localized-state 候选存在潜在重复，入库前需要声明级比较。

**Inspired by.** [Quantum4242/arctan-flatband-criticality @ 8057d4d](https://github.com/Quantum4242/arctan-flatband-criticality/tree/8057d4dbc4535c411e52a9aaae0e8c6b6b6303d1)。

### 5. 铋 A7 半金属的 L 点边界模型

**Theory.** 建立含 A7 晶胞几何和 L 点低能参数的有限矩阵模型，证明指定参数下能带重叠、接触或半金属边界条件的代数判据。

**Assumptions.** 明确晶胞、倒空间点、基组、哈密顿量参数、时间反演或空间对称性和能带排序。变分不等式不能单独当作材料半金属性结论。

**Scope.** 不声称真实铋的完整第一性原理计算、实验相图或材料稳定性。先收敛到可核验的有限模型。

**Overlap.** 可与 `ES-07` 的能带和 `CD-03` 的周期模型连接，但目前目录没有铋 A7 专题。

**Inspired by.** [nicholaskouns-create/bi-a7-semimetal-proofs @ 2f80c88](https://github.com/nicholaskouns-create/bi-a7-semimetal-proofs/tree/2f80c88764be53c16fd25206595ef33215686280)。

### 6. 有限自旋玻璃的 Guerra 型迹恒等式

**Theory.** 对有限 Ising 或 mixed-p 模型，定义插值 Hamiltonian 和配分函数，证明有限体积的 Guerra 型迹恒等式或相应的非负余项分解。

**Assumptions.** 规定随机耦合的概率空间、有限自旋集合、插值参数、平均顺序和归一化。热力学极限必须另列命题。

**Scope.** 不从有限恒等式直接推出 Parisi 极限、相变或自旋玻璃实验结论。

**Overlap.** 目录已有 `CP-02` 和 `CD-33` 的有限 Ising/自旋玻璃结果，新理论应只保留真正新增的插值恒等式。

**Inspired by.** [or4nge19/SpinGlass @ ea5d4ba](https://github.com/or4nge19/SpinGlass/tree/ea5d4bbaa4b8e13a57aea5b4cbc79aeb7048afd5)。

### 7. Heisenberg 二聚体和受挫小晶格基态

**Theory.** 独立定义二聚体、三角形、kagome 小胞或 J1–J2 有限图的 Hamiltonian，逐个证明选定基态能量、简并性或自旋关联式。

**Assumptions.** 每个图、耦合常数、边界条件和自旋表示必须显式化。不同晶格不能合并成一个没有参数范围的泛化定理。

**Scope.** 不声称得到无限晶格基态、长程有序或实验材料相图。

**Overlap.** 二聚体部分需要与 `CD-01`、`CD-08`、`CD-10`、`CD-13` 逐命题去重，kagome 与 J1–J2 可保留为新候选。

**Inspired by.** [richardsondx/lean-quantum-magnetism @ 38b4bec](https://github.com/richardsondx/lean-quantum-magnetism/tree/38b4becc3984dc399e5095ce20e5a24a00c31bbc)。

### 8. Stone–Wales 缺陷下的 Hubbard 符号问题

**Theory.** 对有限纳米石墨烯图及其 Stone–Wales 缺陷，定义 Hubbard 或 DQMC 离散权重，证明指定缺陷和位错结构导致的费米子符号条件、符号变化或符号约束。

**Assumptions.** 写明图的顶点和边、缺陷重连、粒子数、边界、跃迁矩阵和 DQMC 离散化。数值实验结果不能替代符号命题。

**Scope.** 不把有限离散结果推广为所有石墨烯缺陷，也不声称解决符号问题的复杂度。

**Overlap.** 与 `CD-10` 的 Hubbard dimer 和 `CD-27` 的投影 Hubbard 矩有模型层连接，具体缺陷图尚未在目录中单列。

**Inspired by.** [SinanGokmen/qmc-sign-defects @ 50563b3](https://github.com/SinanGokmen/qmc-sign-defects/tree/50563b33a0917c4877721afa12f247c61ef19f21)。

### 9. 磁场 Boris 推进器的离散相位误差

**Theory.** 对均匀磁场中的 Boris 离散更新，证明速度范数保持、旋转结构和相位误差界，并把误差界与步长和回旋频率联系起来。

**Assumptions.** 固定常磁场、无电场或明确的电场版本、步长范围、浮点与实数模型以及误差范数。

**Scope.** 先证明实数离散映射的结构性质，不把它直接解释成材料输运或长期数值稳定性的完整定理。

**Overlap.** 与经典动力学和电磁学目录相连，但材料应用需要单独建模。

**Inspired by.** [tatomodrekilaze/GyroProof @ e299498c](https://github.com/tatomodrekilaze/GyroProof/tree/e299498ce55c97c7da50697ccdf3032711010292)。

### 10. 分子 Hubbard 双电子淬火与端点响应

**Theory.** 对有限分子 Hubbard 双电子模型，定义相互作用淬火和端点观测量，证明在指定初态、耦合和时间区间下的响应界或端点关系。

**Assumptions.** 明确 Hilbert 空间、初态、演化生成元、淬火协议、观测量和时间区间。任何“材料响应”都必须从有限模型定义推出。

**Scope.** 不自动推出真实分子谱、热化或实验时间尺度。

**Overlap.** 与目录 `CD-10`、`CD-37` 和已有 Hubbard 动力学条目存在关系，正式命题应沿用已有定义而不是重复建立模型。

**Inspired by.** [zhineos/interaction-controlled-pair-dynamics @ 1bf5e3d](https://github.com/zhineos/interaction-controlled-pair-dynamics/tree/1bf5e3dc775af08cf6ba701c262d127800dba56d)。

### 11. Hubbard 原子顶点的有限归一化

**Theory.** 对有限轨道 Hubbard 原子，定义一、二粒子顶点和频率或指标求和，证明指定归一化、对称性和守恒恒等式。

**Assumptions.** 先固定有限轨道、温度、频率网格、顶点约定和归一化因子，区分定义展开与实际动力学定理。

**Scope.** 不把有限数组恒等式扩展为连续频率 Ward 恒等式或材料计算结果。

**Overlap.** 与 `MB-02`、`EM-07` 和 `CD-10` 可能共享 Hubbard 定义，需要先查找 Atlas 可复用引理。

**Inspired by.** [tuwien-cms/HubbardAtoms.jl @ 8e682f3](https://github.com/tuwien-cms/HubbardAtoms.jl/tree/8e682f38bacc199940801f4bcc6257137ac4c9f7)。

### 12. Coulomb 晶体判定的有限归约

**Theory.** 对有限点集、离散距离和能量阈值，定义 Coulomb 晶体判定问题，证明某个明确编码的能量窗口判定归约。

**Assumptions.** 公开写出输入编码、距离离散化、能量精度和归约映射。复杂度结论必须包含输入长度和验证算法。

**Scope.** 有限归约不等于一般 Coulomb 晶体问题已证明 NP 完备，也不替代物理晶体最优性。

**Overlap.** 与本文件第 1 项的能量模型可能共享定义，但一个是结构最优性，一个是算法判定问题，应保持命题分离。

**Inspired by.** [Craftyleosteel/NP_Complete_Coulomb_Crystals @ 3e38d6b](https://github.com/Craftyleosteel/NP_Complete_Coulomb_Crystals/tree/3e38d6bf6e9a868d67e0f8e05f56853bb1e63fa6)。

### 13. 三维各向同性弹性逆问题

**Theory.** 在有界三维域和各向同性线性弹性参数化下，定义 Dirichlet-to-Neumann 映射，形式化在明确正则性和边界条件下由映射恢复材料参数的唯一性桥接。

**Assumptions.** 域的边界正则性、Lamé 参数的正性、测量空间、解的存在唯一性和外部 OAI 闭包都必须成为显式前提。

**Scope.** 不把桥接引理误写成完整 Calderón 逆问题，也不声称实验可识别性。

**Overlap.** 与 `LeanSolid` 和固体力学方向相关，但当前目录没有该三维逆问题条目。

**Inspired by.** [AI4Solid/LeanSolid-ResearchCompanions @ b5f6ba6](https://github.com/AI4Solid/LeanSolid-ResearchCompanions/tree/b5f6ba6e23dbbc858641db3dc2140b709d754665)。

### 14. 平坦晶格规范块的 Brillouin 纤维强制性

**Theory.** 对有限周期晶格规范块，定义平坦连接和 Brillouin 纤维矩阵，证明纤维谱的下界、强制性或零模判据。

**Assumptions.** 明确有限晶格、规范群、边界、傅里叶变换、块矩阵和“平坦”的定义，区分有限块结论和连续极限。

**Scope.** 不从有限谱隙直接推出 Yang–Mills 质量隙，也不把矩阵证书解释成连续场论定理。

**Overlap.** 与已有 `QF`、`CD-35` 和晶格规范候选相邻，入库前必须做声明级去重。

**Inspired by.** [lluiseriksson/lattice-gauge-block-coercivity-v2 @ c54e564](https://github.com/lluiseriksson/lattice-gauge-block-coercivity-v2/tree/c54e56433a2395c8d492991b8c303dc3f82f7acf)。

### 15. D4 晶格规范模型的有限相变判据

**Theory.** 对有限 D4 晶格规范模型，定义 plaquette 变量、对偶表示和 Coleman–Weinberg 型有限有效势，证明指定参数下的极值或相变判据。

**Assumptions.** 写清楚有限格点、规范变量、有效势是定义还是由积分推出、参数区间及极值的局部/全局含义。

**Scope.** 有限组合矩阵恒等式不能直接称为连续量子场论的相变，也不等于热力学极限。

**Overlap.** 可能与已有 `QF-37`、`QF-41` 和 `CD-35` 重叠，应先抽取最小新命题。

**Inspired by.** [lluiseriksson/d4-ym-sun-quantum-phase @ 33ccb7d](https://github.com/lluiseriksson/d4-ym-sun-quantum-phase/tree/33ccb7db8c82200efabfa875f8072b8d7f7aca43)。

### 16. SU(3) 局部规范单元与三维单极晶体

**Theory.** 在有限 SU(3) 格点单元上，定义局部规范变量、plaquette 作用量及三维离散单极晶体构型，证明局部作用量差、对偶关系或构型的离散稳定性。

**Assumptions.** 规范群表示、链变量、边界条件、作用量归一化和离散拓扑量必须显式定义。质量隙只能作为另一个带完整桥接的理论。

**Scope.** 不把有限 SU(3) 代数证书称作 QCD 质量隙，也不自动推出连续极限或真实强相互作用。

**Overlap.** 与已有 QF 方向的 Wilson/plaquette 条目潜在重复，应逐声明比较后决定是新理论、补充命题还是合并。

**Inspired by.** [lluiseriksson/qcd-su3-gap-and-3d-monopole-crystal-lean4 @ 55abb2d](https://github.com/lluiseriksson/qcd-su3-gap-and-3d-monopole-crystal-lean4/tree/55abb2df64f3ab43734f672418e1f65cb58abf9a)。

## 暂不转成独立理论的候选

材料审阅表中的 `richardsondx/lean-condensed-matter`、`lean-many-body-rigorous`、`lean-statistical-physics` 和 `tuwien-cms/HubbardAtoms.jl` 含有很有价值的方向清单，但其中部分条目仍是目录或定义。它们先作为来源地图，等逐文件定位后再拆成最小理论。`Cloudhabil/TMMSL`、E8 准晶格项目和若干断裂项目也保留在审阅表中，当前信息不足以写出不带猜测的命题。

## 入库前统一工作流

每个理论进入 Atlas 前都要经过以下步骤：

1. 在 `catalog/`、`docs/imports.md` 和 `docs/census.md` 中查找已有定义和证明，优先复用 Atlas 现有模块。
2. 依据固定来源只提取科学含义，独立写出 `CoelestisStatements/` 中的最小命题和 `CoelestisTest/` 中的非空测试。
3. 把物理假设、边界条件、参数范围和模型近似写成显式假设，列出结论没有覆盖的部分。
4. 完成科学表述复核、Lean 构建和比较器检查后，才分配永久理论 ID 和 proposition ID。
5. 目录中的 `inspired by` 来源只作为出处和研究线索。无明确许可的仓库不复制源码、不作为 `imported` 依赖；Atlas 的证明必须独立书写。

本文件是待办理论草案，不代表任何一项已经形式化、已经证明或已经通过人工科学审核。
