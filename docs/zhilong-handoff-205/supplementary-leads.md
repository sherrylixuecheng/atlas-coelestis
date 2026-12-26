# 源码与讲解中的补充线索：22 个文件的核对

核对方式：读源文件对应段落并手算见证；没有运行 Lean。同一见证只登记一次，22 个文件归并为 12 条，另有 1 条不是反例（KochenSpecker）。

| 所属 ID | 文件 | 见证与核对 | 证据性质 | 剩余缺口 |
| --- | --- | --- | --- | --- |
| AM-14 | DopplerRecoilDiffusion（证明、陈述两份） | 注释说亚多普勒冷却超出二能级模型，指向 AM-14 讲解里的实验反例。它限制模型适用范围，不推翻任何已证等式 | 实验事实，不是形式反例 | 无需形式化；实验文献未核对 |
| ES-02 | EOMCC（证明、陈述） | H=σz，T=[[0,1],[0,0]]，T²=0，手算 e^{-T}He^{T}=[[1,2],[0,-1]]，不是厄米矩阵。正确 | 已有 Lean 定理 `eomcc_not_hermitian` | 无 |
| GR-52 | HawkingPenroseRiccatiExit（证明、陈述） | θ(s)=-1/(1-s) 满足 θ'=-θ²，θ(0)=-1；取 I=(1,∞)，s=1 时仍不在 I 中，所以界必须是严格的 m/a<T。正确 | 已有 Lean 定理 `hawking_penrose_chronological_exit_riccati_sharp` | 见证是实数轴上的抽象模型，不是时空；G07 的 GR-52 已给出 Minkowski 圆锥的真实时空反例 |
| PT-09 / PT-02 | RegularSolution（证明、陈述、测试） | g₁=(y-1/4)²、g₂=(y-3/4)² 的公切线是 0，加入 g₃=-1 后包络不高于 -1，两相不共存。正确 | 测试文件中的 `example` | 见证未作为公开定理导出；G12 的 PT-02 另给端点组成处共存而不相切的反例 |
| QD-05 | McLachlanDiracFrenkel（证明、陈述、测试） | V=ℂ，T=ℝ，H=1，ψ=1：残差 iv-1，v 为实数时模方 1+v²，极小点 v=0；⟨1,iv-1⟩=-1+iv 恒不为零，故 Dirac–Frenkel 无解。正确 | 已有 Lean 定理 `mcLachlan_not_diracFrenkel_realLine` | 无 |
| QA-12 | KochenSpecker（陈述） | 原文是“一维、二维不是任何命题的反例”，说明定理为何要求维数条件 | 不是反例，关键词误中 | 三维情形已由 G08 的 QA-12 证明（d≥3），d=2 有显式赋值 |
| AM-62 | PauliIrreducibleDegeneracy（测试） | 基态能级取两份拷贝，空间 ℂ×ℂ 维数为 2，不是平方数，且有真不变子空间。说明不可约假设不能去掉。正确 | 测试文件中的 `example` | 见证未作为公开定理导出 |
| EA-09 | BornStability（测试） | C11=100、C12=150、C44=50：应变 (1,-1,0,0,0,0) 的能量 C11-C12=-50<0。正确 | Lean 测试定理，一般形式为 `voigtEnergy_tetragonal_nonpos` | 无 |
| SS（Friedel 定律） | FriedelLaw（测试） | f=(1,i)，r=(0,1/4)，h=1：F(1)=1+i·i=0，F(-1)=1+i·(-i)=2。正确 | 已有 Lean 定理 `friedel_fails_of_complex` | 无 |
| MB-09 | explain/MB-09 | 讲解只说明 P、Q、G 条件“不充分”的反例没有覆盖，没有给出见证 | 声明范围，不是反例 | 见证需另找；文献未核对 |
| CR-02 | explain/CR-02 | 两态子体系 [[0,g],[g,Δ]]，g≠0：二聚体 CISD 漏掉同时双激发，能量严格高于单体的两倍 | 已有 Lean 声明 CR-02.5–CR-02.11 | 任意子体系与 √n 标度未形式化 |
| DF-02 | explain/DF-02 | 三角形与正方形两个反例 | 已有 Lean 声明 DF-02.4、DF-02.5 | 本次已证明支撑条件在有能隙时充分且必要，见首批文档 |
| CB-07 | explain/CB-07 | 讲解称最大硬度原理不是定理、存在反例，但没有给出具体反例 | 文字断言 | 需补一个具体见证或文献；未核对 |
| KN-12 | explain/KN-12 | 五反应网络删除逆步骤后失去 Hopf 分岔，反向也不成立 | 上游已有 Lean 声明 `five_reaction_counterexamples`，G03 已精确复核 | 删去逆步骤后的网络恒稳定，纸面证明见 G03；无 Lean 草稿 |
| MD-07 | explain/MD-07 | 单个谐振子的 Nosé–Hoover 动力学不遍历 | G04 对二维中心势、任意热浴质量给出初等的不遍历反例 | 一维谐振子依赖 KAM 文献，只核对到摘要 |
