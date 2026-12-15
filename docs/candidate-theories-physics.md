# 物理理论准备队列

本文件把物理候选整理成可以由 Atlas 独立重写的理论单元。每一项都应先写入
`CoelestisStatements/`，补充物理假设和非空见证，再决定是否进入目录。这里的
`inspired by` 只表示研究线索和问题来源，不表示复制上游代码、接受上游证明，
也不表示该理论已经在 Atlas 中证明。

来源没有明确代码许可时，本文件只保留固定版本链接和科学命题的概述。独立形式化
应重新定义对象和命题，并保留来源归属。固定版本、许可证状态和筛查处置以
`census/survey/screen-merged.csv` 及物理审阅报告为准。

## 优先准备的理论

### 有限周期逆平方链的均匀构型

**Proposed theory.** 对有限周期单元的逆平方相互作用，明确单元长度、粒子位置、
密度和截断能量。目标是证明在来源给定的参数阈值下，均匀构型达到能量下界，
并把等号条件写成位置变量的唯一性或平移等价性。

**Assumptions to state.** 周期边界、有限粒子数、正密度、指数和截断方式必须成为
显式假设。不能把这个有限模型直接写成任意库仑多体晶体定理。

**Atlas comparison.** 先与 `QM-16`、晶格和库仑稳定性条目逐命题比较，确认能量
泛函和等号条件没有重复。

**Inspired by.** [fiveturnll/alternating-coulomb-results](https://github.com/fiveturnll/alternating-coulomb-results/blob/0bbe2e463ea2224e718d292dc248165c4ba110a6/inverse-square/CoulombChain.lean)。

### 特定 Hartree–Fock Hubbard 二聚体的壳层极小

**Proposed theory.** 在有限二聚体模型中，给定交换参数、外场和轨道参数，形式化
壳层构型的全局极小性、唯一性以及精确基态与 Hartree–Fock 见证之间的差异。

**Assumptions to state.** 所有参数范围、轨道归一化、相互作用正性和候选构型必须
直接出现在命题中。数值见证和解析极小性应分开记录。

**Atlas comparison.** 与 `MF-02`、`MF-08` 和现有 Hubbard 条目比较。若只得到
一个参数化的有限模型，应保留模型名称，不能升级为一般 Hartree–Fock 定理。

**Inspired by.** [CXY-one/hf-kinetic](https://github.com/CXY-one/hf-kinetic/tree/04e0fd3d89e0be02585b34ba4c23545cc89ada6c)。

### 各向同性误差下 Grover 搜索的平均成功率

**Proposed theory.** 对有限维搜索、归一化初态和各向同性误差通道，明确步数、
错误参数和理想成功率，证明平均成功概率的混合表达式。把噪声模型和积分测度
作为定义的一部分，避免把来源中的额外积分公理隐藏起来。

**Assumptions to state.** 搜索空间大小、误差分布、独立性和极限顺序需显式给出。
原候选中的自定义积分公理应单独列为待替换的数学缺口。

**Atlas comparison.** 与现有量子算法和噪声通道条目按成功率定义比较，避免把
一个特定噪声模型重复登记为一般 Grover 定理。

**Inspired by.** [lazyoracle/isotropic-grover-proof](https://github.com/lazyoracle/isotropic-grover-proof/blob/522a2a7f7a4164989e850b7ae0ebb183354273b9/IsotropicGroverProof/MainTheorem.lean)。

### 有限非局域游戏的量子值与交换算子值

**Proposed theory.** 在明确的有限二元游戏和策略空间中，分别定义有限维量子值
和 commuting-operator 值，形式化一个值严格小于一而另一个值达到一的分离结果。

**Assumptions to state.** 游戏问题、概率分布、观测算子、策略维度和交换条件必须
逐项写出。策略值的取上确界和可达到性要分成不同命题。

**Atlas comparison.** 与 `QI-04`、Bell 不等式和 Tsirelson 界的现有命题比较，
只在策略和值函数确实不同的时候建立新条目。

**Inspired by.** [leanhnhe091221-boop/explicit-linear-system-game-formalization](https://github.com/leanhnhe091221-boop/explicit-linear-system-game-formalization/tree/714041680d5a13e4e3a83e86e204c5c1f47c00a4)。

### GHZ 二态测量的 Bayes 最优性

**Proposed theory.** 定义二态 GHZ 测量、正性与完备性，在给定先验和 Born 概率的
有限模型中证明该测量达到 Bayes 目标值，并与一类物理 POVM 比较。

**Assumptions to state.** 两个候选态、先验、测量效应、正性、完备性和比较 POVM
的分母下界必须显式化。Bayes 最优应与测量存在性分开登记。

**Atlas comparison.** 与 QI 中已有 POVM、态区分和 GHZ 条目去重，避免把一个
特定参数化的最优测量误写成所有 POVM 的一般最优性。

**Inspired by.** [d3lefts/d3lefts](https://github.com/d3lefts/d3lefts/tree/848317a978a3a07b4f4366661b7f644df391e4b8)。

### 格点规范聚合物展开的 Kotecký–Preiss 条件

**Proposed theory.** 对有限格点规范模型，独立定义聚合物、相容性、权重和配分函数，
证明来源参数区间内的 Kotecký–Preiss 条件与聚合物展开收敛的有限版本。

**Assumptions to state.** 格点、群、耦合参数、权重估计和求和范围要显式列出。该
理论只处理展开管线，不能标成 Yang–Mills 质量隙证明。

**Atlas comparison.** 与 `QF-37`、`QF-44` 的有限格点规范结果比较，优先复用
已有的有限图和规范不变性定义。

**Inspired by.** [navindutta/yang-mills-lean4](https://github.com/navindutta/yang-mills-lean4/tree/c766fca2a81882517511d70fcad9ea5aba8c2e37)。

### 应力张量能量锥的有限代数证书

**Proposed theory.** 在指定正交标架和有限应力、能流分量上，形式化未来锥凸性、
离轴零向量反例及满足弱能量条件的一组充分不等式。

**Assumptions to state.** 度规符号、能量条件定义、时间定向和坐标分量约定必须写
进命题。结果只应被描述为有限代数证书，不能扩展为 Einstein 方程的解或曲率定理。

**Atlas comparison.** 与 `GR-` 方向已有能量条件条目比较，分离点态线性代数和
几何场方程两种层次。

**Inspired by.** [EskimoAI/warpfactory-energy-cone-certificates](https://github.com/EskimoAI/warpfactory-energy-cone-certificates/tree/0ef4b5fc419963099dc43b233120ecdab920a4ff)。

### 有限 Navier–Stokes 型模型的能量与涡量估计

**Proposed theory.** 对来源给定的涡量 PDE、立方体区域和一侧 Dirichlet 边界，
分别形式化 Poincaré 型估计、能量平衡和耦合涡量耗散不增。

**Assumptions to state.** 区域、边界、可微性、积分可交换条件和 PDE 残差必须成为
显式假设。不要将这些条件性估计表述为三维 Navier–Stokes 正则性或全局存在性。

**Atlas comparison.** 与 `FL-` 方向和已有流体力学导入比较，优先抽出能独立复用
的有限区域估计。

**Inspired by.** [vladimirberestnev0-droid/NavierStokesMathlib](https://github.com/vladimirberestnev0-droid/NavierStokesMathlib/tree/047d5a4faa350401d075ca6df658bdb66a150bc6)。

### 有限 Hermitian Cayley 步的切分概率流

**Proposed theory.** 对有限维 Hermitian Hamiltonian 的 Cayley 离散步，定义子空间
切分概率，证明概率变化由中点交换子流给出，并在 Pauli 范数约束下给出有限界。

**Assumptions to state.** 离散步长、投影、态归一化、Hermitian 条件和矩阵范数必须
明确。连续时间极限和一般动力学结论另行处理。

**Atlas comparison.** 与 `QM-` 的有限维动力学、响应和交换子命题比较，保留离散
时间版本的独立身份。

**Inspired by.** [tryggth/incommensurate-cut](https://github.com/tryggth/incommensurate-cut/tree/eb2802b77a9f27b2275b3022be0b30ef1d95f397)。

### 条件性自旋 DFT 的 Levy–Lieb 结构

**Proposed theory.** 在明确的有限或离散自旋密度域中，独立形式化 Levy–Lieb 约束
搜索的凸性、自旋消去关系和坐标伸缩下库仑项的变换。

**Assumptions to state.** 可表象密度、归一化、有限能量、试探态族和局域化输入必须
直接进入假设。条件性 LSDA 接口只能作为模型输入结论，不能冒充完整交换关联泛函
的推导。

**Atlas comparison.** 与 `DF-04`、`DF-06` 及已有 Lieb 约束搜索结果逐声明去重，
优先补充现有条目的缺失桥接命题。

**Inspired by.** [xyzw/tsga_sdft](https://github.com/xyzw/tsga_sdft/tree/cf392ad5009127973069bd63a5f730745f4780d5)。

### 有限平带模型的支撑条件与各向异性阈值

**Proposed theory.** 对有限站点 hopping Hamiltonian，明确支撑外方程，形式化一个
支撑受限本征态条件；另对各向异性 arctan 纤维模型，形式化其 ℓ² 阈值。

**Assumptions to state.** hopping 矩阵、站点集合、边界条件、支撑外残差和阈值参数
必须独立定义。两个同作者模型不能因为名称相近就合并。

**Atlas comparison.** 与 `SS-` 和 `DF-` 中已有平带、晶格谱和电子结构条目比较，
先做命题等价检查。

**Inspired by.** [anisotropic-flatband-cls](https://github.com/Quantum4242/anisotropic-flatband-cls/tree/615f089bfe1edee5b91b226dd2db2d27ecd86baf) 和 [arctan-flatband-criticality](https://github.com/Quantum4242/arctan-flatband-criticality/tree/8057d4dbc4535c411e52a9aaae0e8c6b6b6303d1)。

### Swift–Hohenberg 驻态 PDE

**Proposed theory.** 先选择来源中一个明确的有限域或周期域方程，形式化驻态解的
定义、边界条件和一个可验证的能量或正则性结论。

**Assumptions to state.** 方程参数、函数空间、边界条件和解的存在性不能由名称或
README 推断。若只证明代数残差，应把结果标为方程证书，不称为模式选择定理。

**Atlas comparison.** 与 `50-`、`51-` 和 `53-` 方向已有 PDE 与相变条目比较。

**Inspired by.** [Vilin97/breden-swift-hohenberg-lean](https://github.com/Vilin97/breden-swift-hohenberg-lean/tree/b14e1494288b00b2cd4d9f0fd6a9db61bd44b650)。

## 入库顺序和状态

建议先处理有限周期库仑链、HF 二聚体、GHZ 测量和 Cayley 离散动力学。这些候选的
对象和有限模型边界较清楚，适合先写 statement 和非空测试。格点规范展开、Navier–Stokes
估计、条件性 DFT 和 Swift–Hohenberg 放在第二批，先完成假设和依赖闭包的拆分。

每条候选进入 Atlas 前都要经过以下步骤：固定来源和文件范围，独立写出中英文理论
说明，检查与目录的重复，添加 `CoelestisStatements/` 和测试文件，完成科学审阅，
再由独立证明进入 `Coelestis/`。在这些步骤完成前，候选状态应保持为待准备或待审阅，
不能写成 `imported` 或 `proved`。
