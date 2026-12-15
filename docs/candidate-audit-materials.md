# 材料科学候选审阅表

这份表把材料科学筛查中许可证尚未解决、来源只允许链接、或需要逐声明复核的项目集中起来。它是独立形式化的选题索引，不是第三方代码入库清单。固定提交、原始处置和筛查理由以 [`materials-screen.csv`](../census/survey/materials-screen.csv) 为准。

状态含义如下。

- `已入库索引` 表示该来源已经有 Atlas 的索引或目录记录，后续只做去重和范围核对。
- `候选` 表示筛查记录给出了可识别的科学对象，但尚未完成命题级复核、依赖审计和 Lean 验证。
- `仓库级待核` 表示只有项目描述或标题线索，尚未定位足够具体的声明。
- `排除` 表示当前快照没有可定位的材料科学 Lean 结论，或属于纯数学、工具或综述。

许可证元数据为空、`NOASSERTION` 或仅有仓库徽章，都不能推断出可再分发授权。没有明确授权的来源只保留链接和命题摘要，后续由 Atlas 独立重写定义、命题和证明。

## 已有索引

以下 14 个来源在筛查表中已经标为 `already-indexed`。这里列出它们，防止新的候选批次重复登记。

| 来源 | 固定提交 | 已有索引主题 |
|---|---|---|
| [2003230/lean-quantum-circuits](https://github.com/2003230/lean-quantum-circuits/tree/5e5cb88dcdf15bbffcd825859a9eee184800ebc3) | `5e5cb88d` | LC 正常模、Kron 约化、超导电路串扰界 |
| [AI4Solid/LeanSolid](https://github.com/AI4Solid/LeanSolid/tree/efff140a1685327e0e160a9e72dc2e30692720c3) | `efff140a` | 固体力学基础 |
| [Apsiape/undecidable-phase-diagram](https://github.com/Apsiape/undecidable-phase-diagram/tree/007fbc270ce5769847d70e25733f608e3a82822a) | `007fbc27` | 正温经典晶格模型的不可计算相图 |
| [dazhizhao/Lean-PF](https://github.com/dazhizhao/Lean-PF/tree/67b22c42891c752ca4025d8f53c72403155008f6) | `67b22c42` | 相场断裂 |
| [dicipler-pixel/filament-fracture-lean](https://github.com/dicipler-pixel/filament-fracture-lean/tree/3816c66ad6296a182fe3a1e9657d5f3bcc6c593d) | `3816c66a` | 有限稳定性矩阵模型 |
| [JD-Jones-ASES/crystallographic-restriction-lean](https://github.com/JD-Jones-ASES/crystallographic-restriction-lean/tree/fc03fa9a8f942031e0c3c59539705c18af5f4409) | `fc03fa9a` | 晶体学限制 |
| [lamm-mit/multiscale-fracture-lean](https://github.com/lamm-mit/multiscale-fracture-lean/tree/620cd4c8a4c17d8c5655245f9589348d86e3f05c) | `620cd4c8` | 晶格断裂与裂纹传播 |
| [lluiseriksson/magnetic-holonomy-gauge-qms-ricci-collapse](https://github.com/lluiseriksson/magnetic-holonomy-gauge-qms-ricci-collapse/tree/e15c4687fb1bc9a4d6d966932925141afec74206) | `e15c4687` | 离散规范连接与熵 Ricci 曲率 |
| [mucoucah/physics-open-problems-lean](https://github.com/mucoucah/physics-open-problems-lean/tree/97cf931a734a37540f209cb96783d1746a835d23) | `97cf931a` | 原子能凸性、Lennard–Jones 结晶问题陈述 |
| [naoki-cpp/LeanCondensedMatter](https://github.com/naoki-cpp/LeanCondensedMatter/tree/9d7183be68f5fed8e0ceeffa65358ca00e460358) | `9d7183be` | 凝聚态方向的既有目录条目 |
| [sntntHb/dimer-monomer-bosonization-lean4](https://github.com/sntntHb/dimer-monomer-bosonization-lean4/tree/bf749186ff9ef87f101a42897eca61f224ea2ee3) | `bf749186` | 二聚体模型玻色化 |
| [sntntHb/spherical-helmholtz-lean4](https://github.com/sntntHb/spherical-helmholtz-lean4/tree/3a097e9d33263ac8f92b837b4f138196640ceee1) | `3a097e9d` | 球模型配分函数与 Helmholtz/Casimir 力 |
| [szl-holdings/szl-verified-frontier](https://github.com/szl-holdings/szl-verified-frontier/tree/371acbfc3bcbc2153da935d9977386783fd297f6) | `371acbfc` | 证书化材料科学工作流 |
| [zhineos/hubbard-spectral-moments](https://github.com/zhineos/hubbard-spectral-moments/tree/68828a3248f465cd00a88ca6c12a0bf187cb0549) | `68828a32` | 投影 Hubbard 构型图谱矩 |

## 具体科学候选

这些项目在筛查记录中已经出现了具体模型、定理名称或可辨认的物理量。每一项都需要重新写成 Atlas 的 statement，再决定是否值得证明。链接指向筛查时的固定提交。

| 来源 | 状态 | 可提取的命题方向 | 首要核对点 |
|---|---|---|---|
| [AI4Solid/LeanSolid-ResearchCompanions](https://github.com/AI4Solid/LeanSolid-ResearchCompanions/tree/b5f6ba6e23dbbc858641db3dc2140b709d754665) | 候选 | 三维各向同性弹性逆问题的 Dirichlet-to-Neumann 映射全局唯一性桥接 | 外部 OAI 闭包、LeanSolid 版本、完整许可 |
| [bochencs/opb-p5-hubbard-linear-scaling-lean4](https://github.com/bochencs/opb-p5-hubbard-linear-scaling-lean4/tree/547a5fe63fd24b5cb339f8444f6d0e9fdb4ef07f) | 候选 | Hubbard/CAR 表示与 Pauli 权重上界 | 声明是否超出代数编码，和 MB-02、CD-27 去重 |
| [bochencs/opb-p50-lean-taylor-55](https://github.com/bochencs/opb-p50-lean-taylor-55/tree/2126aaf2598a7c8c767fcbb54676b7bda686a94c) | 候选 | 连续规范场的 curl 逆与磁螺旋度守恒 | `HelicityDefinitions` 缺失，理想极限仍开放 |
| [ChaseCrawff/bcc-sharp](https://github.com/ChaseCrawff/bcc-sharp/tree/6c491ca40379a2ac5db11ce63fa123b35f8efca7) | 候选 | 三维 Coulomb jellium 的 Bravais/BCC 结晶最优性 | Bravais 特例与两点胞结论分开，证书依赖需审计 |
| [Cloudhabil/TMMSL](https://github.com/Cloudhabil/TMMSL/tree/15c9fc9696990c37214dc7d54d26b7207c34dd01) | 仓库级待核 | 拓扑超材料、离散 Hodge–Laplacian、Maxwell–Calladine 刚性 | 逐声明定位，分离材料模型与程序框架 |
| [Craftyleosteel/NP_Complete_Coulomb_Crystals](https://github.com/Craftyleosteel/NP_Complete_Coulomb_Crystals/tree/3e38d6bf6e9a868d67e0f8e05f56853bb1e63fa6) | 候选 | 能量阈值窗口中的 Coulomb 晶体判定归约 | 不把有限归约误写成一般 NP 完备性 |
| [CXY-one/hf-kinetic](https://github.com/CXY-one/hf-kinetic/tree/07305bba660c6aed33e22fc0f96c87bf6757bfbd) | 候选 | 固定外势 Hartree–Fock 动能、三中心体系、Hubbard dimer | 原创部分无公开再授权，模型范围与 vendor Fei 代码分开 |
| [davrens101/eliashberg-tc-bounds](https://github.com/davrens101/eliashberg-tc-bounds/tree/e3e8245fa88c35f79bf0d2763413be076bd28c8f) | 候选 | 声子介导 Eliashberg 理论的有限核临界温度界 | KAY 模型定义、有限核假设与物理温度对应 |
| [dicipler-pixel/seiberg-witten-lean](https://github.com/dicipler-pixel/seiberg-witten-lean/tree/cab240223128f457806e0ed8391bf2cde04ddafd) | 候选 | N=2 超对称 Yang–Mills 的 Seiberg–Witten、磁单极凝聚 | 物理理论与代数演算分界、完整闭包 |
| [fiveturnll/alternating-coulomb-results](https://github.com/fiveturnll/alternating-coulomb-results/tree/0bbe2e463ea2224e718d292dc248165c4ba110a6) | 候选 | 一维交替 Coulomb 链的结晶阈值与均匀构型极小性 | 单元、截断、密度阈值和等号条件 |
| [kqalea/e8-quasicrystal-field-theory](https://github.com/kqalea/e8-quasicrystal-field-theory/tree/752897fdbddf30918c2cc031e076a415d001c078) | 候选 | E8/H3 准晶格上的离散场论与固定晶格恒等式 | 准晶体材料含义、计算引擎和 Lean 辅助结果分开 |
| [lluiseriksson/balaban-dimock-finite-lattice-v2](https://github.com/lluiseriksson/balaban-dimock-finite-lattice-v2/tree/26bf8a67a866cb4f05ae1934de6ba4f58cdbdcec) | 候选 | 有限晶格聚合物分区、立方体 Poincaré 常数、轴规强制性 | 发布版和完整闭包 |
| [lluiseriksson/d4-ym-sun-quantum-phase](https://github.com/lluiseriksson/d4-ym-sun-quantum-phase/tree/33ccb7db8c82200efabfa875f8072b8d7f7aca43) | 候选 | D4 晶格有限规范模型的 Coleman–Weinberg 相变与 plaquette 对偶 | 组合矩阵证书与实际物理桥接，和 QF 条目去重 |
| [lluiseriksson/efron-stein-polymer-influence-b6-v2](https://github.com/lluiseriksson/efron-stein-polymer-influence-b6-v2/tree/49d31c6dd3360c6f69f5710204d8b4cde6742e2e) | 候选 | Efron–Stein 影响界、Z2 Wilson plaquette 障碍 | B6 余项闭合条件和模型解释 |
| [lluiseriksson/lattice-gauge-block-coercivity-v2](https://github.com/lluiseriksson/lattice-gauge-block-coercivity-v2/tree/c54e56433a2395c8d492991b8c303dc3f82f7acf) | 候选 | 平坦晶格规范块型的 Brillouin 纤维谱与强制性 | 有限块与连续极限的范围 |
| [lluiseriksson/nonabelian-envelope-rigidity-lean4](https://github.com/lluiseriksson/nonabelian-envelope-rigidity-lean4/tree/db7c9829856c9db2b517e03758010df5493fd930) | 候选 | 非阿贝尔谱包络界、顶点阿贝尔化与晶体分支 | 声称的 gap 是否只是有限代数模型 |
| [lluiseriksson/qcd-su3-gap-and-3d-monopole-crystal-lean4](https://github.com/lluiseriksson/qcd-su3-gap-and-3d-monopole-crystal-lean4/tree/55abb2df64f3ab43734f672418e1f65cb58abf9a) | 候选 | 有限 SU(3) 局部规范单元、3D Z6 单极晶体 | 作用量差、链变量和物理质量隙不能混称 |
| [naype888-cloud/nrs3-cristales](https://github.com/naype888-cloud/nrs3-cristales/tree/630707d9e0e6e409d69389ee7529ac905d880ba5) | 候选 | 有限方晶格对称约束与谱尺寸关系 | 非商业许可、Physlib 闭包和 fork 来源 |
| [nicholaskouns-create/bi-a7-semimetal-proofs](https://github.com/nicholaskouns-create/bi-a7-semimetal-proofs/tree/2f80c88764be53c16fd25206595ef33215686280) | 候选 | 铋 A7 晶胞、L 点重叠和半金属边界条件 | 当前只见变分不等式，物理约化尚无对应证明 |
| [or4nge19/SpinGlass](https://github.com/or4nge19/SpinGlass/tree/ea5d4bbaa4b8e13a57aea5b4cbc79aeb7048afd5) | 候选 | 有限自旋玻璃 Guerra 型迹恒等式 | Mathlib 兼容性、有限模型与热力学极限 |
| [qiangwu2/approximate-counting-spin-glasses](https://github.com/qiangwu2/approximate-counting-spin-glasses/tree/247caaefc3fdc49f6f84e9825014688650092fee) | 候选 | 混合 p-spin 玻璃的近似计数与物理端点 | 概率模型、误差界、编译和公理 |
| [Quantum4242/arctan-flatband-criticality](https://github.com/Quantum4242/arctan-flatband-criticality/tree/8057d4dbc4535c411e52a9aaae0e8c6b6b6303d1) | 候选 | 各向异性 arctan 平带的临界局域化与谱标度 | 与 35 站点 compact-localized-state 项目逐声明去重 |
| [richardsondx/lean-condensed-matter](https://github.com/richardsondx/lean-condensed-matter/tree/3479741b9d5c01b9c8f6164125679be2a3f7f8) | 候选 | 晶格、声子、能带、BCS gap、Chern 数 | 主题清单和可证明声明分开，逐文件定位 |
| [richardsondx/lean-many-body-rigorous](https://github.com/richardsondx/lean-many-body-rigorous/tree/1771e932eecb272b76e16efe6319504fbe1eb651) | 候选 | 有限谱、基态能、面积律、Hubbard 与 PEPS 类 | 记录类定义不能直接当作定理 |
| [richardsondx/lean-quantum-magnetism](https://github.com/richardsondx/lean-quantum-magnetism/tree/38b4becc3984dc399e5095ce20e5a24a00c31bbc) | 候选 | Heisenberg 二聚体、三角/ kagome / J1-J2 基态类 | 具体 Hamiltonian 和声明逐项核验 |
| [richardsondx/lean-statistical-physics](https://github.com/richardsondx/lean-statistical-physics/tree/1a162ddd029311fcb1f4292c0c4d2feb73de2c81) | 候选 | 渗流权重、自旋玻璃重叠、自避行走和自由能类 | 记录型定义与证明状态 |
| [SinanGokmen/qmc-sign-defects](https://github.com/SinanGokmen/qmc-sign-defects/tree/50563b33a0917c4877721afa12f247c61ef19f21) | 候选 | Stone–Wales 缺陷和位错 Hubbard 纳米石墨烯中的费米子符号问题 | DQMC 数值、Lean 声明与实验材料分开 |
| [tatomodrekilaze/GyroProof](https://github.com/tatomodrekilaze/GyroProof/tree/e299498ce55c97c7da50697ccdf3032711010292) | 候选 | 磁场 Boris 粒子推进器及相位误差界 | 离散更新、误差审计与材料应用范围 |
| [tuwien-cms/HubbardAtoms.jl](https://github.com/tuwien-cms/HubbardAtoms.jl/tree/8e682f38bacc199940801f4bcc6257137ac4c9f7) | 候选 | Hubbard 原子的一、二粒子顶点和归一化 | 与已有 HubbardAtomLean 逐声明比较 |
| [VanGogh7777/c143-lean](https://github.com/VanGogh7777/c143-lean/tree/7024b68fb1f1643c7498f1c18c74e3124b93ea1c) | 候选 | 根 Bose–Hubbard 图识别 | 图模型、谱量和物理映射 |
| [zhineos/interaction-controlled-pair-dynamics](https://github.com/zhineos/interaction-controlled-pair-dynamics/tree/1bf5e3dc775af08cf6ba701c262d127800dba56d) | 候选 | 分子 Hubbard 双电子动力学、相互作用淬火与端点响应 | 区间条件、制备条件和符号证书 |
| [zhongganpage/lean-formalization-generic-no-flat-band-conjecture](https://github.com/zhongganpage/lean-formalization-generic-no-flat-band-conjecture/tree/99acb699f55121f688a3d9727d39c4f1723b4a83) | 候选 | 周期椭圆算子的 generic no-flat-band 结论 | 只选已形式化部分，明确周期性和正则性假设 |
| [zianyan233/non-ferromagnetic-clique-maximizing-model](https://github.com/zianyan233/non-ferromagnetic-clique-maximizing-model/tree/ede82af77324076656db3630e53884ac962266db) | 候选 | 三自旋非 PSD 反例，否定某个 clique-maximizing 猜想逆命题 | 反例的物理解释和数学模型边界 |

## 仓库级待核

以下项目在材料筛查中只有名称、摘要或空描述，尚未得到可以安全改写成科学命题的 Lean 声明：`actions-marketplace-validations/crystal-warden_prism-path`、`blaugelbolic-create/crystalline-lean-public-ci`、`Cloudhabil/yang-mills-lean4`、`DavidLoweOKC/Faith-Thru-Physics-Lean-4-`、`meta-introspector/CrystalAgent`、`Qp1117b/Coupling-Constant-Quantum-Mechanics`。它们保留在筛查表中，下一轮需要先定位源文件和 theorem/lemma，再决定是否进入候选索引。

## 已有其他处置的来源

下面 16 个来源没有重复写入候选表，因为筛查已经给出更具体的处置。它们仍然属于本轮材料清单，后续以原记录为准。

| 来源 | 原处置 |
|---|---|
| `Aghora-Abraham-Global-LLC/APPLIED-HODGE-VOL-I-SOLENOIDAL-MHD-HELICITY-Lean_Formalization` | `admitted-selected` |
| `eprnn/rotor-bond-covariance` | `admitted-selected` |
| `liusr53/dimer-diffraction` | `duplicate-existing-record` |
| `liusr53/phase-retrieval-counterexamples` | `duplicate-prior-survey` |
| `PavelShestun/LeSca` | `duplicate-existing-record` |
| `Quantum4242/anisotropic-flatband-cls` | `duplicate-existing-record` |
| `richardsondx/lean-materials-science` | `duplicate-existing-record` |
| `scottnarmstrong/QED-dev` | `duplicate-existing-record` |
| `Iqumnov/TurtleShell` | `exclude-no-physical-lean-result` |
| `kojix2/crystal-lean` | `exclude-no-physical-lean-result` |
| `suns1232023/HTSIE-Research-Program` | `exclude-no-physical-lean-result` |
| `lluiseriksson/quantum-maxcut-bloch-ball` | `hold-insufficient-evidence` |
| `mathdiscoveries/icosahedral-bloch-planar-grothendieck-bound` | `hold-insufficient-evidence` |
| `mmislan/palomar-p002-binary-polymer-critical-window` | `hold-insufficient-evidence` |
| `mmislan/palomar-p012-sparse-raf-exclusion` | `hold-insufficient-evidence` |
| `navindutta/yang-mills-lean4` | `hold-license` |

本文件因此覆盖 47 个带固定来源链接的条目，并明确列出 16 个已由其他记录处置的条目。材料筛查表共有 128 行，其中 45 行没有可定位的物理 Lean 结论，14 行属于纯数学；这些行仍保留在 CSV 中，没有被假装成科学命题。

材料筛查中另外有 45 个项目被标为没有可定位的物理 Lean 结论，14 个被标为纯数学，另有若干重复来源。它们没有被删掉；完整名称、理由和固定提交仍在筛查表中。重复或已入库的来源必须先走 Atlas 的去重流程。

## 工作顺序

先从 `候选` 项目提取最小声明和依赖，再写 Atlas statement 和非空测试。每条记录应保留固定提交、文件路径、行号、原始许可状态、模型假设和“尚未证明什么”。通过 Lean 构建和命题级科学复核后，才能从候选状态进入目录。当前文件没有新增 catalogue 条目，也没有复制任何无明确授权的源代码。
