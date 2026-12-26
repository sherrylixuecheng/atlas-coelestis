# 志龙第二批任务 · 248 条

[交接首页](zhilong-claude-handoff.md) · [首批五条](zhilong-claude-handoff.md#首批五条) · [回传格式](zhilong-claude-handoff.md#回传格式)

按 `main` 的 `f567718b` 与 2026-12-26 本地工作树核对。248 个 ID 各出现一次，已排除上一批 205 个 ID、本地分工表 126 个 ID 和当时正在认领或排队的 ID。不同 ID 仍可能共用引理，请按末列的分工处理。

- 点击 ID 查看基线目录，点击模块名查看公开源码。导入条目按目录的 `from` 和 `lean` 找上游声明。状态只描述已有结果。
- **本地待验** 共 54 条。已有声明、测试、构建及复核归本地。只推进末列的增量，不重证或重新认领此前的目标。
- 末列提到的本地草稿可能尚未公开或验证。不要把草稿结论当作已证前提。若依赖未公开，回传所需接口和独立可证的部分，跳过重复实现。
- 末列是建议先核对的问题，不断言原文承诺了该推广。标有 **先定范围** 的 64 条原目录未明确欠缺范围，先给出文献定位、原命题与现有陈述的差异。若已有证明覆盖建议方向，回传声明位置并跳过。

## 任务表

### 1 · QuantumFoundations（8 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [QM-07](../catalog/01_QuantumFoundations.toml#L16)<a id="task-qm-07"></a> | proved · [DegeneratePerturbation](../Coelestis/QuantumFoundations/DegeneratePerturbation.lean) | Degenerate perturbation theory | 从有效扰动矩阵构造可微分裂分支，复用 QM-06 的非简并递推。 |
| [QM-09](../catalog/01_QuantumFoundations.toml#L18)<a id="task-qm-09"></a> | proved · [BornOppenheimer](../Coelestis/QuantumFoundations/BornOppenheimer.lean)<br>**本地待验** | Born-Oppenheimer approximation (product ansatz on a finite nuclear grid: exact splitting and residual bound) | **先定范围**　只查如何从孤立能级构造现有乘积近似所需的电子分支。 |
| [QM-12](../catalog/01_QuantumFoundations.toml#L21)<a id="task-qm-12"></a> | imported · 见目录 `from` | Ehrenfest theorem (finite-dimensional form) | 核对位置和动量算符的共同不变定义域。 |
| [QM-13](../catalog/01_QuantumFoundations.toml#L22)<a id="task-qm-13"></a> | proved · [Antisymmetry](../Coelestis/QuantumFoundations/Antisymmetry.lean) | Antisymmetry (Pauli) principle for identical fermions | **先定范围**　核对可分 Hilbert 空间中有限反对称张量的稠密性。 |
| [QM-16](../catalog/01_QuantumFoundations.toml#L25)<a id="task-qm-16"></a> | imported · 见目录 `from` | Racah-Wigner recoupling (3j and 6j symbols) | 先核对 9j 归一化及四角动量耦合态重叠，再处理 6j 求和。 |
| [QM-17](../catalog/01_QuantumFoundations.toml#L28)<a id="task-qm-17"></a> | imported · 见目录 `from` | Courant-Fischer min-max characterization of eigenvalues (finite-dimensional form) | 先补余维约束下的对偶极小极大形式。 |
| [QM-18](../catalog/01_QuantumFoundations.toml#L29)<a id="task-qm-18"></a> | imported · 见目录 `from` | Temple and Kato-Temple eigenvalue enclosures (finite-dimensional form) | 核对无界自伴算符下试探向量所属的定义域与残差条件。 |
| [QM-28](../catalog/01_QuantumFoundations.toml#L37)<a id="task-qm-28"></a> | proved · [ParticleInBox](../Coelestis/QuantumFoundations/ParticleInBox.lean) | Particle in a one-dimensional infinite square well: eigenfunctions, energies and orthonormality | ParticleInBoxCompleteness 已写正弦基 L² 完备性。只做 Dirichlet 算子定义域与自伴性，不重证展开。 |

### 2 · ManyBody（3 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [MB-26](../catalog/02_ManyBody.toml#L40)<a id="task-mb-26"></a> | proved · [WickFourOperatorNormalOrder](../Coelestis/ManyBody/WickFourOperatorNormalOrder.lean) | Four-operator finite fermionic Wick normal ordering | 第一批 MB-04 的 WickMoveThrough 已有任意长度的移项递推。只组合完整正规序求和，先对照 QF-05.1 和 QF-110。 |
| [MB-32](../catalog/02_ManyBody.toml#L46)<a id="task-mb-32"></a> | proved · [SlaterCondon](../Coelestis/ManyBody/SlaterCondon.lean) | Slater–Condon discharge of the Møller–Plesset matrix-element hypotheses | MollerPlessetRSSolution 已处理扰动递推。只从轨道旋转驻值推导 hFockBlock，先核对 MF-04.3。 |
| [MB-38](../catalog/02_ManyBody.toml#L47)<a id="task-mb-38"></a> | proved · [ExchangeCorrelationHole](../Coelestis/ManyBody/ExchangeCorrelationHole.lean) | Exchange-correlation hole in a finite spin-orbital basis: the sum rule (the hole contains exactly one… | 从有限基密度矩阵构造实空间交换洞，并验证积分规则。 |

### 3 · MeanField（4 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [MF-01](../catalog/03_MeanField.toml#L10)<a id="task-mf-01"></a> | proved · [Hartree](../Coelestis/MeanField/Hartree.lean)<br>**本地待验** | Hartree self-consistent field | **先定范围**　只查有限基自洽迭代收敛需要的附加条件。 |
| [MF-10](../catalog/03_MeanField.toml#L28)<a id="task-mf-10"></a> | proved · [HubbardDimerHF](../Coelestis/MeanField/HubbardDimerHF.lean) | Restricted vs unrestricted HF and spin-symmetry breaking | **先定范围**　先查不对称双位点的自旋破缺阈值。 |
| [MF-11](../catalog/03_MeanField.toml#L35)<a id="task-mf-11"></a> | proved · [HartreeFockBogoliubov](../Coelestis/MeanField/HartreeFockBogoliubov.lean)<br>**本地待验** | Hartree-Fock-Bogoliubov theory: projector constraints of a pure generalized density (finite basis) | 只查从广义密度约束到能量驻值方程的推导。 |
| [MF-14](../catalog/03_MeanField.toml#L50)<a id="task-mf-14"></a> | proved · [SpinContamination](../Coelestis/MeanField/SpinContamination.lean)<br>**本地待验** | Spin-squared expectation of an unrestricted determinant | **先定范围**　只查非正交基下重叠矩阵修正，避免重复固定自旋扇区公式。 |

### 4 · Correlation（3 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [CR-02](../catalog/04_Correlation.toml#L11)<a id="task-cr-02"></a> | proved · [SizeConsistency](../Coelestis/Correlation/SizeConsistency.lean) | Size inconsistency of truncated CI | 先查截断子空间在分离体系张量积下的闭合条件。 |
| [CR-11](../catalog/04_Correlation.toml#L20)<a id="task-cr-11"></a> | proved · [MCSCFStationarity](../Coelestis/Correlation/MCSCFStationarity.lean) | MCSCF / CASSCF stationarity | 只查将压缩驻值条件提升到全空间所需的不变性。 |
| [CR-12](../catalog/04_Correlation.toml#L21)<a id="task-cr-12"></a> | proved · [SpinAdaptation](../Coelestis/Correlation/SpinAdaptation.lean)<br>**本地待验** | Spin adaptation and configuration state functions: two-electron open-shell singlet and triplet CSFs | 先推广到复系数并核对共轭约定。 |

### 5 · DFT（6 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [DF-01](../catalog/05_DFT.toml#L10)<a id="task-df-01"></a> | proved · [ThomasFermi](../Coelestis/DFT/ThomasFermi.lean)<br>**本地待验** | Thomas-Fermi theory (atomic scaling law E(a^3 Z, a^3 N) = a^7 E(Z, N)) | **先定范围**　跳过单核缩放，先核对多核位置同步缩放的能量律。 |
| [DF-10](../catalog/05_DFT.toml#L23)<a id="task-df-10"></a> | imported · 见目录 `from` | Janak theorem (lattice form) | 先核对分数占据下能量可微性与 Janak 等式的联系。 |
| [DF-16](../catalog/05_DFT.toml#L29)<a id="task-df-16"></a> | imported · 见目录 `from` | Adiabatic connection (lattice form) | 从格点响应函数的谱表示接入绝热连接涨落耗散公式，先核对虚频积分。 |
| [DF-17](../catalog/05_DFT.toml#L30)<a id="task-df-17"></a> | imported · 见目录 `from` | Sham-Schlueter equation (lattice form) | 从格点投影推广到连续 Green 函数形式，先列出核的可积性条件。 |
| [DF-21](../catalog/05_DFT.toml#L33)<a id="task-df-21"></a> | proved · [PartitionPotential](../Coelestis/DFT/PartitionPotential.lean)<br>**本地待验** | Partition density-functional theory: existence and uniqueness of the partition potential (lattice /… | **先定范围**　只查如何保证极小点存在且位于内点，先处理闭单纯形边界。 |
| [DF-35](../catalog/05_DFT.toml#L50)<a id="task-df-35"></a> | proved · [LiebOxfordLocalization](../Coelestis/DFT/LiebOxfordLocalization.lean) | Occupation-number localization of the indirect pair term toward the Lieb–Oxford bound | 将给定格点占据与实际 N 电子态的边缘密度联系起来。 |

### 6 · Embedding（4 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [EM-03](../catalog/06_Embedding.toml#L12)<a id="task-em-03"></a> | proved · [NonInteractingExact](../Coelestis/Embedding/NonInteractingExact.lean) | DMET is exact for non-interacting systems | 先查加入相互作用后现有分解中失效的等式。 |
| [EM-05](../catalog/06_Embedding.toml#L14)<a id="task-em-05"></a> | proved · [MatchingConditions](../Coelestis/Embedding/MatchingConditions.lean)<br>**本地待验** | Chemical-potential / correlation-potential matching conditions | **先定范围**　只查简并基态时片段粒子数匹配的存在性。 |
| [EM-06](../catalog/06_Embedding.toml#L15)<a id="task-em-06"></a> | proved · [BootstrapEmbedding](../Coelestis/Embedding/BootstrapEmbedding.lean)<br>**本地待验** | Bootstrap embedding | **先定范围**　只查解除冻结中心目标后的自洽不动点。 |
| [EM-07](../catalog/06_Embedding.toml#L16)<a id="task-em-07"></a> | proved · [DMFTSelfConsistency](../Coelestis/Embedding/DMFTSelfConsistency.lean) | DMFT self-consistency (finite-bath form) | 给出自洽映射存在不动点的一组充分条件。 |

### 7 · Relativistic（3 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [RQ-07](../catalog/07_Relativistic.toml#L16)<a id="task-rq-07"></a> | proved · [BreitInteraction](../Coelestis/Relativistic/BreitInteraction.lean)<br>**本地待验** | Frequency-independent Breit interaction at fixed electron separation | **先定范围**　只查由横向传播核推出静态 Breit 矩阵所需的近似。 |
| [RQ-09](../catalog/07_Relativistic.toml#L18)<a id="task-rq-09"></a> | proved · [DouglasKrollHess](../Coelestis/Relativistic/DouglasKrollHess.lean) | Douglas-Kroll-Hess decoupling | 优先核对展开收敛所需的算符范数界。 |
| [RQ-12](../catalog/07_Relativistic.toml#L21)<a id="task-rq-12"></a> | imported · 见目录 `from` | Kinetic balance and Galerkin gap values of a finite free Dirac matrix | 检查加入外势后自由 Dirac 离散谱隙界还能否成立。 |

### 8 · Response（4 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [RS-08](../catalog/08_Response.toml#L17)<a id="task-rs-08"></a> | proved · [CoupledPerturbedHF](../Coelestis/Response/CoupledPerturbedHF.lean) | Coupled-perturbed Hartree-Fock equations | 从轨道驻值条件推导响应方程输入，先对照 MB-32 的矩阵块。 |
| [RS-09](../catalog/08_Response.toml#L18)<a id="task-rs-09"></a> | proved · [RPAStability](../Coelestis/Response/RPAStability.lean) | TDHF/RPA response equations and their stability (Casida form) | **先定范围**　核对稳定矩阵仅半正定时的零模及反例。 |
| [RS-10](../catalog/08_Response.toml#L19)<a id="task-rs-10"></a> | proved · [Hyperpolarizability](../Coelestis/Response/Hyperpolarizability.lean) | Hyperpolarizabilities from higher-order perturbation theory | HyperpolarizabilityMixedPartials 已写混合偏导。只从简单本征值推导光滑本征分支，先查 BS-50。 |
| [RS-11](../catalog/08_Response.toml#L20)<a id="task-rs-11"></a> | proved · [GaugeOrigin](../Coelestis/Response/GaugeOrigin.lean) | Gauge-origin dependence of magnetic properties and gauge-including atomic orbitals | 核对磁屏蔽中原点平移引起的相消项。 |

### 9 · ExcitedStates（3 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [ES-04](../catalog/09_ExcitedStates.toml#L13)<a id="task-es-04"></a> | proved · [BornHuang](../Coelestis/ExcitedStates/BornHuang.lean)<br>**本地待验** | Born-Huang expansion and nonadiabatic coupling terms | **先定范围**　先核对电子基截断后的投影误差，勿复写有限基展开。 |
| [ES-05](../catalog/09_ExcitedStates.toml#L14)<a id="task-es-05"></a> | proved · [NonCrossing](../Coelestis/ExcitedStates/NonCrossing.lean) | von Neumann-Wigner non-crossing rule (two-level form: two real degeneracy conditions if real symmetric,… | 先核对高维矩阵孤立双重简并点的局部二维约化。 |
| [ES-10](../catalog/09_ExcitedStates.toml#L19)<a id="task-es-10"></a> | proved · [TammDancoff](../Coelestis/ExcitedStates/TammDancoff.lean)<br>**本地待验** | Tamm-Dancoff approximation: dropping the B block of the TDHF/RPA equations gives a Hermitian eigenproblem,… | 只核对从 Hartree–Fock 驻值条件到响应块的推导。 |

### 10 · QuantumDynamics（5 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [QD-04](../catalog/10_QuantumDynamics.toml#L13)<a id="task-qd-04"></a> | proved · [DiracFrenkel](../Coelestis/QuantumDynamics/DiracFrenkel.lean) | Dirac-Frenkel time-dependent variational principle | 在光滑流形局部坐标中导出切空间投影。 |
| [QD-06](../catalog/10_QuantumDynamics.toml#L15)<a id="task-qd-06"></a> | proved · [TDHartreeFock](../Coelestis/QuantumDynamics/TDHartreeFock.lean) | Time-dependent Hartree-Fock as Dirac-Frenkel on the Slater manifold | 先核对有限基 TDHF 演化的局部存在唯一性。 |
| [QD-07](../catalog/10_QuantumDynamics.toml#L16)<a id="task-qd-07"></a> | proved · [MCTDH](../Coelestis/QuantumDynamics/MCTDH.lean) | MCTDH equations of motion | 先把两模式约化密度矩阵的计算推广到三模式。 |
| [QD-13](../catalog/10_QuantumDynamics.toml#L32)<a id="task-qd-13"></a> | proved · [WeylMoyalAssembly](../Coelestis/QuantumDynamics/WeylMoyalAssembly.lean)<br>**本地待验** | Wigner function and Moyal bracket: Weyl correspondence and the Moyal evolution equation for the Wigner… | 本地已有 Wigner 高斯演化、Hermite 和多项式 Moyal 模块。只查非二次势下截断余项的控制。 |
| [QD-40](../catalog/10_QuantumDynamics.toml#L57)<a id="task-qd-40"></a> | proved · [FloquetQuasienergyFirstOrder](../Coelestis/QuantumDynamics/FloquetQuasienergyFirstOrder.lean) | First-order Floquet quasienergy perturbation (Hellmann–Feynman form): dε/dg(0) = T⁻¹ ∫₀ᵀ Re⟨u₀(t),… | 核对简单准能级对应的可微 Floquet 分支存在性。 |

### 11 · Bonding（8 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [CB-02](../catalog/11_Bonding.toml#L11)<a id="task-cb-02"></a> | proved · [HeitlerLondon](../Coelestis/Bonding/HeitlerLondon.lean) | Heitler-London valence-bond treatment of H2 (two-configuration secular model with supplied J, K, S: energy… | 补空间交换对称性与自旋单重态、三重态的对应。 |
| [CB-03](../catalog/11_Bonding.toml#L12)<a id="task-cb-03"></a> | proved · [CoulsonFischer](../Coelestis/Bonding/CoulsonFischer.lean) | Full valence bond and full CI coincide in the same basis | 已有 Rayleigh 商下确界相等。只查最小值取到的充分条件。 |
| [CB-05](../catalog/11_Bonding.toml#L14)<a id="task-cb-05"></a> | proved · [MullikenElectronegativity](../Coelestis/Bonding/MullikenElectronegativity.lean) | Mulliken electronegativity | 在明确系综假设下核对整数电子数两侧的能量斜率。 |
| [CB-09](../catalog/11_Bonding.toml#L17)<a id="task-cb-09"></a> | proved · [ElectronegativityEqualization](../Coelestis/Bonding/ElectronegativityEqualization.lean) | Electronegativity equalization | 从能量二阶展开说明二次模型的余项条件。 |
| [CB-10](../catalog/11_Bonding.toml#L18)<a id="task-cb-10"></a> | proved · [QTAIM](../Coelestis/Bonding/QTAIM.lean)<br>**本地待验** | QTAIM ingredients: zero integrated Laplacian on a zero-flux Cartesian box and additivity of region populations | 从平面零通量面推广到光滑曲面，列出散度定理的边界条件。 |
| [CB-11](../catalog/11_Bonding.toml#L19)<a id="task-cb-11"></a> | proved · [MaximumHardness](../Coelestis/Bonding/MaximumHardness.lean) | Maximum hardness variational principle at fixed chemical potential (fixed-endpoint negative-softness form) | 从泛函正则性推导端点 Taylor 余项界，勿复写给定余项下的二次比较。 |
| [CB-15](../catalog/11_Bonding.toml#L23)<a id="task-cb-15"></a> | proved · [ElectrostaticForce](../Coelestis/Bonding/ElectrostaticForce.lean)<br>**本地待验** | Electrostatic Hellmann-Feynman force theorem on a fixed electron grid | ElectrostaticForceSimpleLevel 已处理固定网格单能级。只做基随核位置变化的导数修正。 |
| [CB-17](../catalog/11_Bonding.toml#L25)<a id="task-cb-17"></a> | proved · [ChemicalPotentialElectronegativity](../Coelestis/Bonding/ChemicalPotentialElectronegativity.lean) | Electronegativity as minus the Lagrange multiplier in a finite site model, with the Sanderson direction of… | 从泛函的一阶变分导出粒子数约束下的乘子方程。 |

### 12 · Intermolecular（10 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [IM-01](../catalog/12_Intermolecular.toml#L10)<a id="task-im-01"></a> | proved · [AxialMultipole](../Coelestis/Intermolecular/AxialMultipole.lean)<br>**本地待验** | Multipole expansion of the electrostatic interaction energy, axial version (collinear point charges) | 先补三维点电荷展开的首项与余项界。 |
| [IM-02](../catalog/12_Intermolecular.toml#L11)<a id="task-im-02"></a> | proved · [LongRangePerturbation](../Coelestis/Intermolecular/LongRangePerturbation.lean) | Long-range perturbation theory: electrostatic, induction and dispersion energies | 先查远距离展开首个未保留项的误差估计。 |
| [IM-04](../catalog/12_Intermolecular.toml#L13)<a id="task-im-04"></a> | proved · [CasimirPolder](../Coelestis/Intermolecular/CasimirPolder.lean) | Casimir-Polder integral for C6 from dynamic polarizabilities | **先定范围**　先查各向异性极化率张量下的积分公式。 |
| [IM-06](../catalog/12_Intermolecular.toml#L15)<a id="task-im-06"></a> | proved · [SAPT](../Coelestis/Intermolecular/SAPT.lean) | Symmetry-adapted perturbation theory (SAPT): symmetrized Rayleigh-Schrödinger energy formulas along a… | 先核对 SAPT 级数在谱隙假设下的收敛范围。 |
| [IM-08](../catalog/12_Intermolecular.toml#L17)<a id="task-im-08"></a> | proved · [KirkwoodSolvation](../Coelestis/Intermolecular/KirkwoodSolvation.lean)<br>**本地待验** | Kirkwood multipole solvation in a spherical cavity (screening factors for separated multipole modes,… | 从给定电荷分布构造球内外解，先处理有限多极项。 |
| [IM-09](../catalog/12_Intermolecular.toml#L18)<a id="task-im-09"></a> | proved · [OnsagerReactionField](../Coelestis/Intermolecular/OnsagerReactionField.lean) | Onsager reaction field | OnsagerPolarizableDipole 已写极化自洽因子。只做球形内外 Laplace 解的唯一性。 |
| [IM-10](../catalog/12_Intermolecular.toml#L19)<a id="task-im-10"></a> | proved · [COSMOScaling](../Coelestis/Intermolecular/COSMOScaling.lean) | Conductor-like screening (COSMO) scaling | 从导体边界条件导出离散表面电荷方程。 |
| [IM-11](../catalog/12_Intermolecular.toml#L20)<a id="task-im-11"></a> | proved · [AxilrodTellerMuto](../Coelestis/Intermolecular/AxilrodTellerMuto.lean)<br>**本地待验** | Axilrod-Teller-Muto triple-dipole dispersion energy (angular factor from the assumed cyclic triple-dipole… | 从微扰求和推导三偶极收缩项。 |
| [IM-12](../catalog/12_Intermolecular.toml#L21)<a id="task-im-12"></a> | proved · [OrientationAveraging](../Coelestis/Intermolecular/OrientationAveraging.lean)<br>**本地待验** | Keesom orientation-averaged dipole-dipole energy and Debye induction energy (leading order in 1/kT) | 先做连续球面上的取向积分。 |
| [IM-14](../catalog/12_Intermolecular.toml#L23)<a id="task-im-14"></a> | proved · [LondonPerturbation](../Coelestis/Intermolecular/LondonPerturbation.lean) | London inverse-sixth dispersion from finite-basis dipolar perturbation | **先定范围**　先查无穷基极限的求和与积分交换条件。 |

### 13 · Symmetry（3 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [SY-04](../catalog/13_Symmetry.toml#L13)<a id="task-sy-04"></a> | proved · [HamiltonianBlock](../Coelestis/Symmetry/HamiltonianBlock.lean) | Symmetry-adapted block diagonalization of the Hamiltonian | 只做重数大于一时的等型分量分块，证明重数空间上的矩阵结构。 |
| [SY-08](../catalog/13_Symmetry.toml#L17)<a id="task-sy-08"></a> | proved · [PolyaEnumeration](../Coelestis/Symmetry/PolyaEnumeration.lean) | Polya enumeration of isomers | 将着色计数推广到带权循环指标。 |
| [SY-17](../catalog/13_Symmetry.toml#L26)<a id="task-sy-17"></a> | proved · [RennerPseudoJahnTeller](../Coelestis/Symmetry/RennerPseudoJahnTeller.lean)<br>**本地待验** | Renner-Teller splitting of a Π doublet and two-state pseudo-Jahn-Teller softening | 只查由二次软化判据到非零极小点的推导条件。 |

### 14 · ChemicalGraph（2 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [CG-01](../catalog/14_ChemicalGraph.toml#L10)<a id="task-cg-01"></a> | imported · 见目录 `from` | Molecular graphs: nonnegative cycle rank (zero for forests), alkane hydrogen count and even closed walks… | 先核对圈空间维数与 e − v + c 的等式，复用已有森林推论。 |
| [CG-11](../catalog/14_ChemicalGraph.toml#L20)<a id="task-cg-11"></a> | proved · [AlkaneEnumeration](../Coelestis/ChemicalGraph/AlkaneEnumeration.lean)<br>**本地待验** | Cayley enumeration of alkanes | **先定范围**　只查固定骨架的轨道计数如何推广到按碳数汇总，先核对树的价数约束。 |

### 15 · StatMech（6 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [SM-04](../catalog/15_StatMech.toml#L13)<a id="task-sm-04"></a> | imported · 见目录 `from` | Ideal gas: adiabatic law pV^γ = const, extensivity of the Sackur–Tetrode entropy and the Gibbs gap,… | 从含 1/N! 的正则配分函数和 Stirling 估计导出 Sackur–Tetrode 公式。 |
| [SM-09](../catalog/15_StatMech.toml#L18)<a id="task-sm-09"></a> | imported-statement-extended · 见目录 `from` | Exact 1D Ising chain in zero field with free boundaries: correlations and free energy | 先补周期边界的有限链配分函数。 |
| [SM-16](../catalog/15_StatMech.toml#L31)<a id="task-sm-16"></a> | proved · [MayerVirial](../Coelestis/StatMech/MayerVirial.lean)<br>**本地待验** | Mayer virial expansion through cubic order for finite-site bonds | 先补高一阶的双连通图恒等式。 |
| [SM-35](../catalog/15_StatMech.toml#L63)<a id="task-sm-35"></a> | proved · [IsingCoefficientPoleDensity](../Coelestis/StatMech/IsingCoefficientPoleDensity.lean) | Density of the union of simple poles of formal Ising overlap coefficients under sector-sum hypotheses | **先定范围**　只查实际 Ising 扇区和数据是否满足输入，跳过合成见证。 |
| [SM-36](../catalog/15_StatMech.toml#L64)<a id="task-sm-36"></a> | proved · [RandomBatchAlmostSure](../Coelestis/StatMech/RandomBatchAlmostSure.lean) | Almost-sure uniform trajectory accuracy of random-batch couplings for mollified Coulomb and screened… | **先定范围**　先查去掉核的光滑化时误差常数的依赖。 |
| [SM-41](../catalog/15_StatMech.toml#L69)<a id="task-sm-41"></a> | proved · [BoseTrapCriticalTemperature](../Coelestis/StatMech/BoseTrapCriticalTemperature.lean) | Ideal Bose gas in an isotropic 3D harmonic trap (semiclassical density of states): k_B T_c = hbar omega… | 从离散谐振子能级和推导连续态密度近似的误差。 |

### 16 · Kinetics（1 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [KN-32](../catalog/16_Kinetics.toml#L41)<a id="task-kn-32"></a> | proved · [BrusselatorHopf](../Coelestis/Kinetics/BrusselatorHopf.lean) | Brusselator: unique fixed point (A, B/A), its Jacobian and the linear Hopf condition at B_c = 1 + A^2 with… | 核对临界参数处线性化之外的局部分岔条件。 |

### 17 · RateTheory（4 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [RT-06](../catalog/17_RateTheory.toml#L15)<a id="task-rt-06"></a> | proved · [VariationalTSTCrossings](../Coelestis/RateTheory/VariationalTSTCrossings.lean) | Variational TST upper bound | 仅查连续时间分割面的单向通量及 Boltzmann 权重，跳过离散轨迹计数。 |
| [RT-14](../catalog/17_RateTheory.toml#L23)<a id="task-rt-14"></a> | proved · [SmoluchowskiFirstPassage](../Coelestis/RateTheory/SmoluchowskiFirstPassage.lean)<br>**本地待验** | Mean first-passage time formula for one-dimensional Smoluchowski diffusion over a barrier (double-integral… | **先定范围**　只从首达时间过程推出后向方程，先查停止时刻的可积条件。 |
| [RT-15](../catalog/17_RateTheory.toml#L24)<a id="task-rt-15"></a> | proved · [CanonicalTSTMomentumFlux](../Coelestis/RateTheory/CanonicalTSTMomentumFlux.lean) | Eyring rate from a canonical one-way dividing-surface flux | 从全相空间平均推出可分乘积形式，分割面通量部分与 RT-06 共用。 |
| [RT-17](../catalog/17_RateTheory.toml#L26)<a id="task-rt-17"></a> | proved · [FluxFluxCorrelation](../Coelestis/RateTheory/FluxFluxCorrelation.lean) | Flux–side and flux–flux correlation functions in finite dimension: d/dt C_fs(t) = C_ff(t), its integrated… | 先核对长时间平台与物理反应速率的对应，跳过已证相关函数恒等式。 |

### 18 · Thermodynamics（3 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [TH-22](../catalog/18_Thermodynamics.toml#L35)<a id="task-th-22"></a> | proved · [BinaryVaporLiquid](../Coelestis/Thermodynamics/BinaryVaporLiquid.lean)<br>**本地待验** | Gibbs–Konovalov and Duhem–Margules relations for binary vapour–liquid equilibrium | **先定范围**　只核对共存曲线存在和正则性，不重做切线代数。 |
| [TH-41](../catalog/18_Thermodynamics.toml#L58)<a id="task-th-41"></a> | proved · [HessLaw](../Coelestis/Thermodynamics/HessLaw.lean) | Hess's law of constant heat summation (formalized model: reaction enthalpy Σ νᵢ Hᵢ of fixed species… | 核对反应网络中循环热和为零与物种势存在的逆向关系。 |
| [TH-48](../catalog/18_Thermodynamics.toml#L65)<a id="task-th-48"></a> | proved · [LeChatelierBraun](../Coelestis/Thermodynamics/LeChatelierBraun.lean) | Le Chatelier-Braun shift of one chemical equilibrium: d xi*/dT = Delta_rH / (T G_xixi) and d xi*/dp =… | LeChatelierBraunBranch 已写单反应隐函数存在、局部唯一和响应公式。只做多反应情形，先在反应坐标 Hessian 可逆时构造局部向量分支。 |

### 19 · VibrationRotation（6 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [VR-07](../catalog/19_VibrationRotation.toml#L16)<a id="task-vr-07"></a> | proved · [TellerRedlich](../Coelestis/VibrationRotation/TellerRedlich.lean) | Teller-Redlich product rule | 先分离平动和转动零模，再核对振动频率乘积。 |
| [VR-08](../catalog/19_VibrationRotation.toml#L17)<a id="task-vr-08"></a> | proved · [FranckCondon](../Coelestis/VibrationRotation/FranckCondon.lean) | Franck-Condon principle | FranckCondonFactorization 已写 Condon 矩阵元因式分解。只处理不同振动频率下的基态重叠。 |
| [VR-11](../catalog/19_VibrationRotation.toml#L23)<a id="task-vr-11"></a> | proved · [NuclearSpinStatistics](../Coelestis/VibrationRotation/NuclearSpinStatistics.lean)<br>**本地待验** | Nuclear-spin statistics: ortho and para statistical weights of rotational levels of homonuclear diatomics | **先定范围**　NuclearSpinStatisticsSigned 已写双核交换扇区维数与符号。只核对电子和振动态交换符号如何进入选择规则。 |
| [VR-13](../catalog/19_VibrationRotation.toml#L31)<a id="task-vr-13"></a> | proved · [WatsonHamiltonianAssembly](../Coelestis/VibrationRotation/WatsonHamiltonianAssembly.lean)<br>**本地待验** | Watson simplified vibration-rotation Hamiltonian and Coriolis coupling | WatsonClassicalHamiltonian 和 WatsonSumRules 已写经典分解与求和。只核对从笛卡尔 Laplace 算子到量子动能的变换。 |
| [VR-14](../catalog/19_VibrationRotation.toml#L32)<a id="task-vr-14"></a> | proved · [HerzbergTeller](../Coelestis/VibrationRotation/HerzbergTeller.lean)<br>**本地待验** | Herzberg-Teller vibronic coupling (first-order dipole model): amplitude decomposition, Condon-forbidden… | 从允许态的微扰混合推导偶极矩斜率。 |
| [VR-22](../catalog/19_VibrationRotation.toml#L40)<a id="task-vr-22"></a> | proved · [PoschlTellerBoundStates](../Coelestis/VibrationRotation/PoschlTellerBoundStates.lean) | Bound states of the integer-depth Pöschl–Teller well: energies −κ²(N−n)² and explicit eigenfunctions by… | 先查整数深度势的束缚态穷尽性，散射部分对照 VR-10。 |

### 20 · ClassicalDynamics（10 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [MD-06](../catalog/20_ClassicalDynamics.toml#L15)<a id="task-md-06"></a> | proved · [Langevin](../Coelestis/ClassicalDynamics/Langevin.lean) | Langevin dynamics has the Gibbs invariant measure (the Gibbs density is a stationary solution of the… | 从 Langevin 随机方程推出生成元，勿重复 Gibbs 稳态代入。 |
| [MD-09](../catalog/20_ClassicalDynamics.toml#L23)<a id="task-md-09"></a> | proved · [EwaldGaussian](../Coelestis/ClassicalDynamics/EwaldGaussian.lean)<br>**本地待验** | Ewald screening on a periodic line: Gaussian image and reciprocal sums | 先补三维周期库仑自能修正。 |
| [MD-11](../catalog/20_ClassicalDynamics.toml#L35)<a id="task-md-11"></a> | proved · [FreeEnergyPerturbation](../Coelestis/ClassicalDynamics/FreeEnergyPerturbation.lean) | Zwanzig free-energy perturbation identity (finite state space) | 将有限求和推广到一般测度下的 Boltzmann 积分，明确配分函数有限、非零及支撑条件。 |
| [MD-12](../catalog/20_ClassicalDynamics.toml#L36)<a id="task-md-12"></a> | proved · [ThermodynamicIntegration](../Coelestis/ClassicalDynamics/ThermodynamicIntegration.lean) | Thermodynamic integration: dF/dlambda = <dU/dlambda>_lambda (finite state space) | 给出连续构型积分中参数求导与积分交换的充分条件。 |
| [MD-13](../catalog/20_ClassicalDynamics.toml#L37)<a id="task-md-13"></a> | proved · [BennettAcceptanceRatio](../Coelestis/ClassicalDynamics/BennettAcceptanceRatio.lean)<br>**本地待验** | MBAR estimating equations, reduction to Bennett acceptance ratio, and two-state bridge optimality | 核对固定规范后多态估计方程解的唯一性条件。 |
| [MD-14](../catalog/20_ClassicalDynamics.toml#L38)<a id="task-md-14"></a> | proved · [UmbrellaReweighting](../Coelestis/ClassicalDynamics/UmbrellaReweighting.lean) | Umbrella sampling reweighting: unbiased averages from a biased ensemble (finite state space) | 在一般测度下核对偏置采样与目标分布的支撑及重加权，复用 MD-11。 |
| [MD-16](../catalog/20_ClassicalDynamics.toml#L40)<a id="task-md-16"></a> | proved · [ShakeRattle](../Coelestis/ClassicalDynamics/ShakeRattle.lean)<br>**本地待验** | SHAKE/RATTLE relations: momentum reversal, position recursion, and conditional form preservation | ShakeRattleGradient 已处理约束求导及切向性。仅研究约束雅可比满秩时乘子的局部存在唯一性。 |
| [MD-19](../catalog/20_ClassicalDynamics.toml#L43)<a id="task-md-19"></a> | proved · [SphericalWallVirialPressure](../Coelestis/ClassicalDynamics/SphericalWallVirialPressure.lean) | Clausius virial theorem and pressure (step: spherical-wall virial pressure with explicit pair forces and… | 先复用首批 MD-08 的壁面项，核对从粒子轨道到长期压力的极限。 |
| [MD-21](../catalog/20_ClassicalDynamics.toml#L33)<a id="task-md-21"></a> | proved · [LJClusterForce](../Coelestis/ClassicalDynamics/LJClusterForce.lean) | Stationarity and a separation bound for Lennard–Jones clusters (separation bound for LJ8) | **先定范围**　只查分离下界能否推广到一般粒子数，先对照 MD-10 的极小构型。 |
| [MD-27](../catalog/20_ClassicalDynamics.toml#L45)<a id="task-md-27"></a> | proved · [MetropolisConvergence](../Coelestis/ClassicalDynamics/MetropolisConvergence.lean) | Geometric convergence of the finite symmetric-proposal Metropolis chain to its target law | 由有限链不可约且非周期推出某次幂严格为正。 |

### 22 · Electrochemistry（2 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [EC-17](../catalog/22_Electrochemistry.toml#L26)<a id="task-ec-17"></a> | proved · [RandlesSevcik](../Coelestis/Electrochemistry/RandlesSevcik.lean) | Randles-Sevcik peak-current scaling (sqrt(v) scaling of the semi-infinite planar diffusion current, given… | 从半空间扩散方程及边界通量推出半阶积分。 |
| [EC-20](../catalog/22_Electrochemistry.toml#L29)<a id="task-ec-20"></a> | proved · [OnsagerConductivity](../Coelestis/Electrochemistry/OnsagerConductivity.lean)<br>**本地待验** | Kohlrausch sqrt(c) form of the Debye-Hueckel-Onsager conductivity from given electrophoretic and… | 推导电泳项或弛豫项的一个系数，勿重做平方根代数。 |

### 24 · Spectroscopy（2 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [SP-14](../catalog/24_Spectroscopy.toml#L25)<a id="task-sp-14"></a> | proved · [DexterTransfer](../Coelestis/Spectroscopy/DexterTransfer.lean) | Dexter exchange energy transfer | 由轨道重叠的空间衰减推导交换转移率的距离依赖。 |
| [SP-18](../catalog/24_Spectroscopy.toml#L29)<a id="task-sp-18"></a> | proved · [ForsterKinetics](../Coelestis/Spectroscopy/ForsterKinetics.lean) | Förster transfer from dipole coupling and competing decay channels | **先定范围**　只查取向分布平均的适用条件，先复用上一批 SP-07。 |

### 25 · Analytical（1 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [AN-05](../catalog/25_Analytical.toml#L14)<a id="task-an-05"></a> | proved · [PlateTheory](../Coelestis/Analytical/PlateTheory.lean) | Plate theory of chromatography | 先给出离散塔板模型到连续停留时间分布的一步极限。 |

### 26 · Organic（4 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [OR-01](../catalog/26_Organic.toml#L10)<a id="task-or-01"></a> | proved · [FrontierOrbitals](../Coelestis/Organic/FrontierOrbitals.lean) | Frontier molecular orbital (HOMO-LUMO) control of reactivity (formalized as the two-orbital Hückel… | 核对前线轨道混合与实际势垒排序之间缺少的假设。 |
| [OR-03](../catalog/26_Organic.toml#L12)<a id="task-or-03"></a> | proved · [PericyclicCorrelation](../Coelestis/Organic/PericyclicCorrelation.lean)<br>**本地待验** | Finite electrocyclic orbital correlation and two-state crossing | 区分轨道相关与势垒结论，核对能否由前者单独推出后者。 |
| [OR-12](../catalog/26_Organic.toml#L21)<a id="task-or-12"></a> | proved · [CycloadditionSelection](../Coelestis/Organic/CycloadditionSelection.lean) | Woodward-Hoffmann orbital correlation for thermal suprafacial [2+2] and [4+2] cycloadditions in a Hückel model | 从端点轨道对称性推导成键性质，勿直接假设端点标签。 |
| [OR-13](../catalog/26_Organic.toml#L22)<a id="task-or-13"></a> | proved · [KineticThermodynamicControl](../Coelestis/Organic/KineticThermodynamicControl.lean) | Kinetic versus thermodynamic control of two competing products | 先补动力学轨道向热力学稳态的收敛条件。 |

### 27 · Inorganic（7 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [IC-01](../catalog/27_Inorganic.toml#L10)<a id="task-ic-01"></a> | proved · [TermSymbols](../Coelestis/Inorganic/TermSymbols.lean) | Russell-Saunders term symbols for equivalent electrons and Hund rules (p2, p3, p4, d2 terms from… | 将计数表与角动量投影同时本征空间的维数对应。 |
| [IC-04](../catalog/27_Inorganic.toml#L13)<a id="task-ic-04"></a> | proved · [AngularOverlap](../Coelestis/Inorganic/AngularOverlap.lean) | Angular overlap model | 先补 π 键对晶场分裂的一项贡献。 |
| [IC-05](../catalog/27_Inorganic.toml#L14)<a id="task-ic-05"></a> | proved · [TanabeSugano](../Coelestis/Inorganic/TanabeSugano.lean)<br>**本地待验** | Tanabe-Sugano diagrams (octahedral d² spin-triplet sector) | 转向 d² 单重态的 Racah C 项，跳过三重态。 |
| [IC-06](../catalog/27_Inorganic.toml#L15)<a id="task-ic-06"></a> | proved · [OrgelDiagramAssembly](../Coelestis/Inorganic/OrgelDiagramAssembly.lean)<br>**本地待验** | Orgel diagrams | 先从 Slater 积分推导一个项能参数。 |
| [IC-09](../catalog/27_Inorganic.toml#L18)<a id="task-ic-09"></a> | proved · [WadeMingosAssembly](../Coelestis/Inorganic/WadeMingosAssembly.lean)<br>**本地待验** | Wade–Mingos rules (formalized as skeletal-electron-pair counting) | 只查引入径向与切向混合后，成键能级数保持的充分条件。 |
| [IC-10](../catalog/27_Inorganic.toml#L19)<a id="task-ic-10"></a> | proved · [Isolobal](../Coelestis/Inorganic/Isolobal.lean)<br>**本地待验** | Isolobal analogy (formalized model: matched frontier orbitals with close energies and couplings give close… | **先定范围**　核对轨道匹配从对称性数据推出的充分条件。 |
| [IC-11](../catalog/27_Inorganic.toml#L20)<a id="task-ic-11"></a> | proved · [LatticeEnergy](../Coelestis/Inorganic/LatticeEnergy.lean)<br>**本地待验** | Born-Lande and Kapustinskii lattice energy | 只核对一种晶体结构的 Madelung 常数如何进入能量公式。 |

### 28 · Biochemistry（1 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [BC-11](../catalog/28_Biochemistry.toml#L20)<a id="task-bc-11"></a> | proved · [ZimmBragg](../Coelestis/Biochemistry/ZimmBragg.lean)<br>**本地待验** | Zimm-Bragg helix-coil transition | **先定范围**　先查非均匀链的分配函数递推，跳过齐次开链极限。 |

### 31 · ChemicalEngineering（3 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [CE-06](../catalog/31_ChemicalEngineering.toml#L15)<a id="task-ce-06"></a> | proved · [Fick](../Coelestis/ChemicalEngineering/Fick.lean) | Fick laws of diffusion | FickSlabL2Existence 涉及平板 L² 解。只做矩形区域二维扩散，先给出可分离初值的解。 |
| [CE-08](../catalog/31_ChemicalEngineering.toml#L17)<a id="task-ce-08"></a> | proved · [Micromixing](../Coelestis/ChemicalEngineering/Micromixing.lean)<br>**本地待验** | Danckwerts-Zwietering segregation and maximum-mixedness bounds (exponential RTD: segregated vs perfectly… | 将离散停留时间分布推广到一般概率测度，先核对积分存在性。 |
| [CE-11](../catalog/31_ChemicalEngineering.toml#L24)<a id="task-ce-11"></a> | proved · [WeiszPrater](../Coelestis/ChemicalEngineering/WeiszPrater.lean) | Weisz-Prater criterion for internal diffusion limitation | 先推导小参数下效率因子误差的下一项，核对常数最优性。 |

### 32 · ClassicalMechanics（1 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [CM-28](../catalog/32_ClassicalMechanics.toml#L46)<a id="task-cm-28"></a> | proved · [KapitzaPendulum](../Coelestis/ClassicalMechanics/KapitzaPendulum.lean)<br>**本地待验** | Kapitza pendulum: stabilization of the inverted pendulum by fast vertical driving | 给出有限时间平均近似的误差界。 |

### 33 · Electromagnetism（4 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [EL-12](../catalog/33_Electromagnetism.toml#L21)<a id="task-el-12"></a> | proved · [DipoleRadiation](../Coelestis/Electromagnetism/DipoleRadiation.lean) | Radiated power of an oscillating electric dipole (from the prescribed radiation field: angular… | 从 Maxwell 方程推导振荡偶极子的远区场。 |
| [EL-25](../catalog/33_Electromagnetism.toml#L34)<a id="task-el-25"></a> | proved · [Waveguide](../Coelestis/Electromagnetism/Waveguide.lean) | Waveguide modes and cutoff frequencies of a hollow perfectly conducting guide (rectangular guide:… | 核对矩形截面 TE 与 TM 模的完备性及零模排除。 |
| [EL-27](../catalog/33_Electromagnetism.toml#L36)<a id="task-el-27"></a> | proved · [AbrahamLorentz](../Coelestis/Electromagnetism/AbrahamLorentz.lean) | Abraham-Lorentz radiation reaction force | 先用有限时长外力核对预加速与末端条件的关系。 |
| [EL-79](../catalog/33_Electromagnetism.toml#L87)<a id="task-el-79"></a> | proved · [LienardPower](../Coelestis/Electromagnetism/LienardPower.lean) | Lienard (relativistic Larmor) power q^2 gamma^6 (\|a\|^2 - \|v x a\|^2/c^2)/(6 pi eps0 c^3) from the… | 从 Liénard–Wiechert 辐射场积分推导功率，避免复写速度代数。 |

### 34 · SpecialRelativity（2 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [SR-02](../catalog/34_SpecialRelativity.toml#L11)<a id="task-sr-02"></a> | proved · [VelocityAddition](../Coelestis/SpecialRelativity/VelocityAddition.lean) | Relativistic velocity addition and additivity of rapidity | 核对非共线速度合成的横向分量。 |
| [SR-09](../catalog/34_SpecialRelativity.toml#L18)<a id="task-sr-09"></a> | proved · [Ignatowsky](../Coelestis/SpecialRelativity/Ignatowsky.lean) | Lorentz transformations from the relativity principle without the light postulate | 核对因果性假设如何限制变换常数 K 的符号，排除只有零速度的退化域。 |

### 35 · GeneralRelativity（5 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [GR-06](../catalog/35_GeneralRelativity.toml#L15)<a id="task-gr-06"></a> | proved · [NewtonianLimit](../Coelestis/GeneralRelativity/NewtonianLimit.lean) | Newtonian limit: weak-field slow-motion Einstein equations reduce to the Poisson equation | **先定范围**　先检查静态弱场展开的二阶余项。 |
| [GR-13](../catalog/35_GeneralRelativity.toml#L22)<a id="task-gr-13"></a> | proved · [PenroseSingularity](../Coelestis/GeneralRelativity/PenroseSingularity.lean) | Penrose null incompleteness from focusing and causal-geometric hypotheses | 将一个聚焦输入从陷获曲面几何及能量条件推出。 |
| [GR-25](../catalog/35_GeneralRelativity.toml#L43)<a id="task-gr-25"></a> | proved · [KomarMass](../Coelestis/GeneralRelativity/KomarMass.lean) | Komar mass of a stationary spacetime (static spherically symmetric metrics with g_tt g_rr = -1 on… | 核对从微分形式的 Stokes 定理到静态边界积分的定向约定。 |
| [GR-40](../catalog/35_GeneralRelativity.toml#L59)<a id="task-gr-40"></a> | imported · 见目录 `from` | Causal-diamond dimension bounds from boundary exchange and focusing budgets | **先定范围**　从具体时空模型核对一条聚焦预算假设的来源。 |
| [GR-59](../catalog/35_GeneralRelativity.toml#L70)<a id="task-gr-59"></a> | proved · [KerrSmarr](../Coelestis/GeneralRelativity/KerrSmarr.lean) | Smarr formula M = 2 T_H S + 2 Omega_H J and Christodoulou irreducible mass for closed-form Kerr horizon… | KerrFirstLaw 已写参数微分形式。只做度规的视界量与代数闭式的对应，先核对面积。 |

### 36 · AdvancedQuantum（6 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [QA-02](../catalog/36_AdvancedQuantum.toml#L11)<a id="task-qa-02"></a> | proved · [StoneVonNeumann](../Coelestis/AdvancedQuantum/StoneVonNeumann.lean) | Stone-von Neumann theorem (finite version: irreducible clock-shift Weyl pairs over Z/N are unique) | 先核对连续 Weyl 表示中强连续性和不可约性的用途。 |
| [QA-08](../catalog/36_AdvancedQuantum.toml#L19)<a id="task-qa-08"></a> | proved · [LippmannSchwinger](../Coelestis/AdvancedQuantum/LippmannSchwinger.lean) | Lippmann-Schwinger equation and convergence of the Born series for weak potentials | 由自由哈密顿量构造预解式，列明谱参数范围。 |
| [QA-54](../catalog/36_AdvancedQuantum.toml#L32)<a id="task-qa-54"></a> | proved · [CookBornMeasurability](../Coelestis/AdvancedQuantum/CookBornMeasurability.lean) | Measurable weak-interaction Cook packets above a positive energy cutoff | 只核对波包张成的稠密性，逆波算符留给 QA-66。 |
| [QA-55](../catalog/36_AdvancedQuantum.toml#L33)<a id="task-qa-55"></a> | proved · [CookDistortedPacket](../Coelestis/AdvancedQuantum/CookDistortedPacket.lean) | Weak-coupling distorted wave families and an L2 packet bound | **先定范围**　核对正截断趋零时波包界是否一致。 |
| [QA-65](../catalog/36_AdvancedQuantum.toml#L23)<a id="task-qa-65"></a> | proved · [AharonovBohmFiniteRingScopeClosed](../Coelestis/AdvancedQuantum/AharonovBohmFiniteRingScopeClosed.lean) | Integer flux periodicity of the fixed-radius magnetic-ring spectrum | 核对定半径通量周期性推广到径向自由度时的算子定义域。 |
| [QA-66](../catalog/36_AdvancedQuantum.toml#L31)<a id="task-qa-66"></a> | proved · [ReverseCookGenerator](../Coelestis/AdvancedQuantum/ReverseCookGenerator.lean) | Reverse Cook wave-limit completeness on a supplied sector (given integrable interaction decay on a dense set) | 核对逆波极限与正向极限的复合何时为恒等。 |

### 37 · QuantumFieldTheory（5 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [QF-13](../catalog/37_QuantumFieldTheory.toml#L40)<a id="task-qf-13"></a> | proved · [CallanSymanzikRunningAssembly](../Coelestis/QuantumFieldTheory/CallanSymanzikRunningAssembly.lean) | Callan-Symanzik equation and one-loop running of couplings | QEDRadialPolarizationSubtraction 已写径向减除和截断极限。只核对从完整张量到标量投影的条件，不重写一圈系数。 |
| [QF-43](../catalog/37_QuantumFieldTheory.toml#L106)<a id="task-qf-43"></a> | imported · 见目录 `from` | Conditional finite-volume L² contraction for the SU(N) Wilson transfer kernel | **先定范围**　核对有限体积收缩常数能否对格点数一致。 |
| [QF-98](../catalog/37_QuantumFieldTheory.toml#L56)<a id="task-qf-98"></a> | proved · [WeinbergWittenPacketCharge](../Coelestis/QuantumFieldTheory/WeinbergWittenPacketCharge.lean) | Conditional Weinberg–Witten helicity bound from localized charge packets | **先定范围**　WeinbergWittenRepresentation 与 WeinbergWittenGaussianCharge 已处理表示界及高斯波包。只检查非高斯局域化族所需的一致可积性。 |
| [QF-125](../catalog/37_QuantumFieldTheory.toml#L85)<a id="task-qf-125"></a> | proved · [GellMannLowVariableGapIncoming](../Coelestis/QuantumFieldTheory/GellMannLowVariableGapIncoming.lean) | Adiabatic theorem with explicit constant for a two-band Hamiltonian with variable gap on the half line | GellMannLowUniformLimit 已处理一致极限。只构造给定生成元的传播子及逆，避免重写绝热误差界。 |
| [QF-153](../catalog/37_QuantumFieldTheory.toml#L60)<a id="task-qf-153"></a> | proved · [UnruhRapidityPoleSubtraction](../Coelestis/QuantumFieldTheory/UnruhRapidityPoleSubtraction.lean) | Unruh effect (step: strip holomorphy, reversed regulator and double-pole subtraction of the accelerated… | 先核对带状解析性如何给出边界分布的 KMS 关系。 |

### 38 · ParticlePhysics（6 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [PP-02](../catalog/38_ParticlePhysics.toml#L11)<a id="task-pp-02"></a> | proved · [GellMannNishijima](../Coelestis/ParticlePhysics/GellMannNishijima.lean) | Gell-Mann-Nishijima relation Q = I3 + Y/2 | **先定范围**　先查从夸克计数到多粒子表示中电荷算符的对应。 |
| [PP-04](../catalog/38_ParticlePhysics.toml#L13)<a id="task-pp-04"></a> | proved · [GellMannOkubo](../Coelestis/ParticlePhysics/GellMannOkubo.lean) | Gell-Mann-Okubo mass formula (first-order strange-spurion breaking) | GellMannOkubo 已写由等变性得到八重态关系。只核对等变性从表示分解推出的条件。 |
| [PP-23](../catalog/38_ParticlePhysics.toml#L42)<a id="task-pp-23"></a> | proved · [MSWEffect](../Coelestis/ParticlePhysics/MSWEffect.lean) | MSW effect: matter-enhanced neutrino mixing sin^2 2theta_m and the resonance condition | MSWOscillation 已写常密度出现概率。只做分段常密度传播算子的复合。 |
| [PP-32](../catalog/38_ParticlePhysics.toml#L51)<a id="task-pp-32"></a> | proved · [YangMillsBianchi](../Coelestis/ParticlePhysics/YangMillsBianchi.lean) | Non-Abelian Bianchi identity for second-order connection jets (three directions, one cyclic index triple) | YangMillsBianchiGeneral 已写任意指标和四维特例。只核对如何从光滑联络推出二阶导数交换及相应的喷射假设。 |
| [PP-38](../catalog/38_ParticlePhysics.toml#L57)<a id="task-pp-38"></a> | proved · [PartonTensor](../Coelestis/ParticlePhysics/PartonTensor.lean) | Transverse DIS tensor for massless collinear spin-1/2 partons | NaivePartonConvolution 已写壳条件与张量组装。只检查 δ 函数积分的雅可比及归一化。 |
| [PP-51](../catalog/38_ParticlePhysics.toml#L25)<a id="task-pp-51"></a> | proved · [SU2FinitePfaffianScopeClosed](../Coelestis/ParticlePhysics/SU2FinitePfaffianScopeClosed.lean) | Finite skew-block and Pfaffian parity assembly | **先定范围**　核对正则斜对称块失去可逆性时的奇偶性结论。 |

### 39 · NuclearPhysics（4 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [NP-05](../catalog/39_NuclearPhysics.toml#L14)<a id="task-np-05"></a> | proved · [Yukawa](../Coelestis/NuclearPhysics/Yukawa.lean) | Yukawa potential from static exchange of a massive boson | 从点源的分布方程推出原点归一化，勿重复非零半径的径向解。 |
| [NP-07](../catalog/39_NuclearPhysics.toml#L16)<a id="task-np-07"></a> | proved · [WignerSupermultiplet](../Coelestis/NuclearPhysics/WignerSupermultiplet.lean)<br>**本地待验** | Wigner SU(4) supermultiplet degeneracy under exact symmetry | 先构造一个尚未覆盖的多核子多重态。 |
| [NP-10](../catalog/39_NuclearPhysics.toml#L19)<a id="task-np-10"></a> | proved · [EffectiveRange](../Coelestis/NuclearPhysics/EffectiveRange.lean) | Effective-range expansion of the s-wave phase shift: uniqueness of (a, r0) and the hard-sphere case | 先核对短程势下有效程展开的存在性。 |
| [NP-17](../catalog/39_NuclearPhysics.toml#L26)<a id="task-np-17"></a> | proved · [AxialRotorNilsson](../Coelestis/NuclearPhysics/AxialRotorNilsson.lean) | Axial rigid-rotor bands and symmetry-sector block structure of a Nilsson-form Hamiltonian (oscillator,… | 从旋转表示推出半周转动相位，不把它作为输入。 |

### 40 · AMOPhysics（7 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [AM-04](../catalog/40_AMOPhysics.toml#L13)<a id="task-am-04"></a> | proved · [LinearStark](../Coelestis/AMOPhysics/LinearStark.lean) | Linear Stark effect of the hydrogen n = 2 level | StarkDipoleElement 已写 2s 与 2p₀ 的偶极矩积分。只做其余矩阵元消失的选择定则。 |
| [AM-11](../catalog/40_AMOPhysics.toml#L20)<a id="task-am-11"></a> | proved · [JaynesCummings](../Coelestis/AMOPhysics/JaynesCummings.lean) | Jaynes-Cummings model: dressed-state spectrum and vacuum Rabi oscillations | JaynesCummingsFock 已写激发数分区、块矩阵和基态。只做一般初态在各扇区的演化组装，先限定有限支撑。 |
| [AM-26](../catalog/40_AMOPhysics.toml#L38)<a id="task-am-26"></a> | proved · [PurcellEnhancement](../Coelestis/AMOPhysics/PurcellEnhancement.lean) | Resonant single-mode Purcell enhancement | **先定范围**　核对非共振失谐时增强因子的推广。 |
| [AM-32](../catalog/40_AMOPhysics.toml#L50)<a id="task-am-32"></a> | imported · 见目录 `from` | Brillouin light-scattering frequency shift under isotropic equal-wavevector phase matching | **先定范围**　核对入射与散射波数不等时的频移表达式。 |
| [AM-48](../catalog/40_AMOPhysics.toml#L35)<a id="task-am-48"></a> | proved · [SisyphusPopulationLag](../Coelestis/AMOPhysics/SisyphusPopulationLag.lean) | Stationary phase lag and finite-speed mean force in the reduced Sisyphus model | **先定范围**　只查由布居动力学导出约化相位方程的条件，先与 AM-58 分工。 |
| [AM-55](../catalog/40_AMOPhysics.toml#L65)<a id="task-am-55"></a> | proved · [FanoOpticalAbsorption](../Coelestis/AMOPhysics/FanoOpticalAbsorption.lean) | Optical line shape under a supplied self-energy boundary value | **先定范围**　先复用 AM-45.2，核对复耦合下的边界值。 |
| [AM-58](../catalog/40_AMOPhysics.toml#L34)<a id="task-am-58"></a> | proved · [SisyphusPhaseAverage](../Coelestis/AMOPhysics/SisyphusPhaseAverage.lean) | Sisyphus phase moments and averaged coefficients | 只查相位平均与长时间极限交换的条件，保留 AM-48 的动力学任务。 |

### 41 · CriticalPhenomena（3 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [CP-04](../catalog/41_CriticalPhenomena.toml#L13)<a id="task-cp-04"></a> | proved · [KramersWannierGridDuality](../Coelestis/CriticalPhenomena/KramersWannierGridDuality.lean) | Kramers-Wannier duality and the 2D Ising critical point sinh(2 beta_c J) = 1, assuming a unique… | IsingCriticalRateAssembly、IsingCriticalPressureSlope 和 CP-05 的谱推导由本地负责。仅核对从谱公式到非解析性的文献步骤，列缺失引理，不另写组装。 |
| [CP-49](../catalog/41_CriticalPhenomena.toml#L97)<a id="task-cp-49"></a> | proved · [HarrisArmBound](../Coelestis/CriticalPhenomena/HarrisArmBound.lean) | Harris–Kesten threshold from joint exclusion of four symmetric increasing primal and dual events | **先定范围**　只核对四个事件的联合排除假设如何由平面几何推出。 |
| [CP-102](../catalog/41_CriticalPhenomena.toml#L15)<a id="task-cp-102"></a> | proved · [IsingStripPressure](../Coelestis/CriticalPhenomena/IsingStripPressure.lean) | Finite-width Ising transfer pressure identities | 有限宽压力恒等式及 CP-04、CP-05 谱公式由本地负责。只整理不同边界约定下的归一化与极限次序，避免并行写谱证明。 |

### 42 · Nonequilibrium（4 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [NE-15](../catalog/42_Nonequilibrium.toml#L24)<a id="task-ne-15"></a> | proved · [GallavottiCohen](../Coelestis/Nonequilibrium/GallavottiCohen.lean) | Steady-state fluctuation theorem for Markov jump processes (Gallavotti-Cohen symmetry of the… | 先查倾斜生成元最大本征值与长时间累积量生成函数的联系。 |
| [NE-20](../catalog/42_Nonequilibrium.toml#L44)<a id="task-ne-20"></a> | proved · [HatanoSasa](../Coelestis/Nonequilibrium/HatanoSasa.lean)<br>**本地待验** | Hatano-Sasa relation (finite-state Markov chain with a stepwise switched protocol) | 只核对连续驱动极限的收敛条件。 |
| [NE-36](../catalog/42_Nonequilibrium.toml#L58)<a id="task-ne-36"></a> | proved · [PeriodicBirkhoff](../Coelestis/Nonequilibrium/PeriodicBirkhoff.lean)<br>**本地待验** | Pointwise Birkhoff convergence on periodic orbits | PeriodicBirkhoff 已写可逆保测情形的条件期望极限。只查非可逆保测变换的推广，优先复用上游结果。 |
| [NE-39](../catalog/42_Nonequilibrium.toml#L61)<a id="task-ne-39"></a> | proved · [JumpGeneratorUncertainty](../Coelestis/Nonequilibrium/JumpGeneratorUncertainty.lean) | Finite-time thermodynamic uncertainty relation for stationary Markov jump networks given the generator… | 从跃迁过程推出弱生成元方程，先复用本地 NE-16 的跳跃过程模块。 |

### 43 · CondensedMatter（7 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [CD-05](../catalog/43_CondensedMatter.toml#L16)<a id="task-cd-05"></a> | proved · [CooperPair](../Coelestis/CondensedMatter/CooperPair.lean) | Cooper instability: a bound pair for arbitrarily weak attraction above a Fermi sea | CooperPairOperator 已写本征方程与唯一束缚态。只核对非常数态密度下束缚态的充分条件。 |
| [CD-18](../catalog/43_CondensedMatter.toml#L46)<a id="task-cd-18"></a> | proved · [LondonHalfspace](../Coelestis/CondensedMatter/LondonHalfspace.lean)<br>**本地待验** | London equations: a static magnetic field decays as exp(-x/lambda_L) into a superconducting half-space | **先定范围**　LondonHalfspace 已从双旋度方程得到平面半空间衰减。只做有限厚平板双边边值问题。 |
| [CD-19](../catalog/43_CondensedMatter.toml#L47)<a id="task-cd-19"></a> | proved · [RingFluxQuantization](../Coelestis/CondensedMatter/RingFluxQuantization.lean)<br>**本地待验** | Flux quantization: the flux through a superconducting ring is an integer multiple of h/2e | **先定范围**　RingFluxQuantization 已写零超电流情形。只做非零超电流时磁通与环流项的组合量子化。 |
| [CD-21](../catalog/43_CondensedMatter.toml#L50)<a id="task-cd-21"></a> | proved · [JosephsonTwoMode](../Coelestis/CondensedMatter/JosephsonTwoMode.lean)<br>**本地待验** | Balanced two-mode junction equations: sinusoidal pair-transfer current and voltage-driven phase rates | 只推导非平衡布居下的相位与粒子数耦合项。 |
| [CD-33](../catalog/43_CondensedMatter.toml#L69)<a id="task-cd-33"></a> | imported · key-step-assumed · 见目录 `from` | Conditional uniform spectral-gap bounds for periodic spin-one Heisenberg chains | 暂不重写条件谱隙界。先定位一个有限种子界的证书及可复验误差，再核对空间矩不等式。 |
| [CD-39](../catalog/43_CondensedMatter.toml#L75)<a id="task-cd-39"></a> | proved · [DeltaCombBandGap](../Coelestis/CondensedMatter/DeltaCombBandGap.lean) | Local Kronig–Penney gap edge for a repulsive delta comb | DeltaCombBandGap 已写局部带隙边界。只研究下一带边的位置与端点唯一性。 |
| [CD-93](../catalog/43_CondensedMatter.toml#L100)<a id="task-cd-93"></a> | proved · [NagaokaCompleteGraphAssembly](../Coelestis/CondensedMatter/NagaokaCompleteGraphAssembly.lean) | Nagaoka one-hole ground state on a complete positive hopping graph | 核对纤维自旋算符与物理总自旋算符在单空穴子空间的对应。 |

### 44 · ContinuumMechanics（10 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [FL-12](../catalog/44_ContinuumMechanics.toml#L23)<a id="task-fl-12"></a> | proved · [KuttaJoukowski](../Coelestis/ContinuumMechanics/KuttaJoukowski.lean) | Kutta-Joukowski lift theorem for counterclockwise-positive circulation (F_y = -rho U Gamma) | KuttaJoukowski 已有 Blasius 围道推导。只做从速度势与边界无穿透条件推出所需假设。 |
| [FL-15](../catalog/44_ContinuumMechanics.toml#L26)<a id="task-fl-15"></a> | proved · [KolmogorovForcedLimit](../Coelestis/ContinuumMechanics/KolmogorovForcedLimit.lean) | Kolmogorov four-fifths law for homogeneous isotropic turbulence (from the stationary Karman-Howarth-Monin… | KolmogorovInertialLimit 已涉及移动尺度极限。只核对实际解族能否给出统一误差界。 |
| [FL-16](../catalog/44_ContinuumMechanics.toml#L28)<a id="task-fl-16"></a> | proved · [LaxEntropy](../Coelestis/ContinuumMechanics/LaxEntropy.lean) | Lax entropy condition for shocks in hyperbolic conservation laws | LaxEntropy 已写局部 Hugoniot 速度导数和相邻族不等式。只做非凸标量通量下的弦条件。 |
| [FL-18](../catalog/44_ContinuumMechanics.toml#L29)<a id="task-fl-18"></a> | proved · [RayleighTaylor](../Coelestis/ContinuumMechanics/RayleighTaylor.lean)<br>**本地待验** | Rayleigh–Taylor growth rate from linearized interface matching | **先定范围**　RayleighTaylor 已写线性界面正模增长率。只做有限深度边界修正。 |
| [FL-19](../catalog/44_ContinuumMechanics.toml#L30)<a id="task-fl-19"></a> | proved · [KelvinHelmholtz](../Coelestis/ContinuumMechanics/KelvinHelmholtz.lean)<br>**本地待验** | Kelvin–Helmholtz dispersion from vortex-sheet matching | KelvinHelmholtz 已写正模匹配与色散。只做表面张力对不稳定区间的影响。 |
| [FL-24](../catalog/44_ContinuumMechanics.toml#L36)<a id="task-fl-24"></a> | proved · [LinearBarotropicAcoustics](../Coelestis/ContinuumMechanics/LinearBarotropicAcoustics.lean)<br>**本地待验** | One-dimensional linear barotropic acoustics | **先定范围**　LinearBarotropicAcoustics 已写三维与任意维线性波动方程。只做从非线性方程到线性系统的余项估计。 |
| [FL-29](../catalog/44_ContinuumMechanics.toml#L44)<a id="task-fl-29"></a> | imported · key-step-assumed · 见目录 `from` | Rational oscillatory-shear energy, variation and separation model | 由环面上的连续 Sobolev 估计推出一项 Variation 假设，勿重新包装有理数模型。 |
| [FL-38](../catalog/44_ContinuumMechanics.toml#L53)<a id="task-fl-38"></a> | proved · [RayleighInflectionIdentity](../Coelestis/ContinuumMechanics/RayleighInflectionIdentity.lean)<br>**本地待验** | Rayleigh inflection necessity from the imaginary identity | 从 Rayleigh 方程和边界条件推出虚部积分恒等式。 |
| [FL-39](../catalog/44_ContinuumMechanics.toml#L54)<a id="task-fl-39"></a> | proved · [KolmogorovRadialBalance](../Coelestis/ContinuumMechanics/KolmogorovRadialBalance.lean)<br>**本地待验** | Integration step of the four-fifths law given the inviscid radial balance (formalized model) | **先定范围**　只推导径向平衡输入，先对照 FL-15 的强迫极限，避免重复积分。 |
| [FL-56](../catalog/44_ContinuumMechanics.toml#L18)<a id="task-fl-56"></a> | proved · [EulerVorticityStretching](../Coelestis/ContinuumMechanics/EulerVorticityStretching.lean) | Euler material curl derivative and vorticity stretching | 只核对由光滑涡量方程到弱形式所需的正则性。 |

### 45 · Plasma（8 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [PL-17](../catalog/45_Plasma.toml#L55)<a id="task-pl-17"></a> | proved · [MagneticMirror](../Coelestis/Plasma/MagneticMirror.lean)<br>**本地待验** | Magnetic mirror: conservation of energy and of the magnetic moment mu gives the loss-cone condition sin^2… | **先定范围**　只推导缓变磁场中磁矩近似守恒的误差，不重写镜点代数。 |
| [PL-18](../catalog/45_Plasma.toml#L56)<a id="task-pl-18"></a> | proved · [GuidingCentreDrifts](../Coelestis/Plasma/GuidingCentreDrifts.lean)<br>**本地待验** | Guiding-centre drifts: exact E x B drift in uniform fields and the first-order grad-B drift of a charged… | **先定范围**　只查非均匀场下导引中心近似误差，跳过均匀场回旋解。 |
| [PL-22](../catalog/45_Plasma.toml#L63)<a id="task-pl-22"></a> | proved · [AppletonHartree](../Coelestis/Plasma/AppletonHartree.lean) | Cold-plasma (Appleton-Hartree) dispersion relation in Stix form, with S, D, P as inputs, and the electron… | 从冷流体线性化推导一个 Stix 张量系数。 |
| [PL-42](../catalog/45_Plasma.toml#L85)<a id="task-pl-42"></a> | proved · [VlasovPoissonSelfConsistentEnergy](../Coelestis/Plasma/VlasovPoissonSelfConsistentEnergy.lean)<br>**本地待验** | Total energy and Casimir conservation for smooth spatially periodic one-dimensional Vlasov transport with… | **先定范围**　只核对弱正则性下能量恒等式的极限交换，勿复写光滑守恒律。 |
| [PL-63](../catalog/45_Plasma.toml#L86)<a id="task-pl-63"></a> | proved · [VlasovUnboundedVelocityWork](../Coelestis/Plasma/VlasovUnboundedVelocityWork.lean) | Kinetic work balance for periodic Vlasov transport on the full velocity line | **先定范围**　只查速度无穷远通量消失的矩条件，先核对 PL-42 的使用范围。 |
| [PL-73](../catalog/45_Plasma.toml#L32)<a id="task-pl-73"></a> | proved · [MHDNegativeEnergy](../Coelestis/Plasma/MHDNegativeEnergy.lean) | Negative-energy ideal-MHD displacement growth | 先查负能位移增长适用的算子定义域，避开本地 MHD 增长组装。 |
| [PL-75](../catalog/45_Plasma.toml#L38)<a id="task-pl-75"></a> | proved · [WoltjerHelicityFlow](../Coelestis/Plasma/WoltjerHelicityFlow.lean) | Finite-mode Woltjer flow: helicity conservation and the helicity lower bound on energy | 只查达到能量下界的等号条件，勿把螺度守恒改写为能量守恒。 |
| [PL-77](../catalog/45_Plasma.toml#L50)<a id="task-pl-77"></a> | proved · [VlasovPoissonFieldSplit](../Coelestis/Plasma/VlasovPoissonFieldSplit.lean) | Near–far field split for Vlasov–Poisson, abstract kernel form (near-zone kernel bound hKernel and… | 只查实际库仑核满足近区估计的条件，先核对上游核界。 |

### 46 · QuantumInformation（3 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [QI-113](../catalog/46_QuantumInformation.toml#L128)<a id="task-qi-113"></a> | proved · [CommutingHolevo](../Coelestis/QuantumInformation/CommutingHolevo.lean) | Holevo bound (classical common-eigenbasis form with full-support mean state) | **先定范围**　先查去掉平均态满支撑条件的支撑限制，非交换推广先对照 QI-09。 |
| [QI-137](../catalog/46_QuantumInformation.toml#L140)<a id="task-qi-137"></a> | proved · [StabilizerTableauSynthesis](../Coelestis/QuantumInformation/StabilizerTableauSynthesis.lean) | Stabilizer tableau reduction modulo phase: H/S/CNOT circuits of at most m(5n) gates bring commuting… | **先定范围**　StabilizerTableauSynthesis 已有忽略相位的门序列和容量界。只核对相位恢复，不重做主元归约。 |
| [QI-143](../catalog/46_QuantumInformation.toml#L150)<a id="task-qi-143"></a> | proved · [ConcatenatedThreshold](../Coelestis/QuantumInformation/ConcatenatedThreshold.lean) | Concatenation recursion for an n-ary fault tree with independent leaf faults (counting step of the… | ConcatenatedThreshold 已写独立叶节点的递推界。只核对从实际容错电路到该失败树的条件。 |

### 47 · Astrophysics（3 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [AC-08](../catalog/47_Astrophysics.toml#L17)<a id="task-ac-08"></a> | proved · [Chandrasekhar](../Coelestis/Astrophysics/Chandrasekhar.lean) | Chandrasekhar mass limit for white dwarfs (Newtonian index-3 polytrope: mass independent of central… | 先查指数 3 的 Lane–Emden 正则解在中心附近的存在性。 |
| [AC-37](../catalog/47_Astrophysics.toml#L46)<a id="task-ac-37"></a> | proved · [ToomreCriterion](../Coelestis/Astrophysics/ToomreCriterion.lean) | Toomre criterion Q = c_s kappa/(pi G Sigma) > 1 for axisymmetric stability of a thin gas disk | 从薄盘线性扰动方程导出轴对称色散关系，跳过既有判据代数。 |
| [AC-40](../catalog/47_Astrophysics.toml#L26)<a id="task-ac-40"></a> | proved · [BondiPhysicalFields](../Coelestis/Astrophysics/BondiPhysicalFields.lean) | Scope-closed Bondi physical-field reconstruction and conditional uniqueness interface | 本地 AC-16 与 AC-45 在做 Bondi 流及内区渐近。仅核对已有唯一性接口的适用范围，列出未接入前提。 |

### 48 · SolidState（6 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [SS-04](../catalog/48_SolidState.toml#L16)<a id="task-ss-04"></a> | imported · 见目录 `from` | Bloch theorem (finite periodic lattice) | 先核对连续平移表示的 Bloch 纤维分解条件。 |
| [SS-07](../catalog/48_SolidState.toml#L19)<a id="task-ss-07"></a> | proved · [MadelungChain](../Coelestis/SolidState/MadelungChain.lean) | Madelung constants and lattice sums | 核对三维格点求和中截断形状及求和顺序的影响。 |
| [SS-15](../catalog/48_SolidState.toml#L29)<a id="task-ss-15"></a> | imported · 见目录 `from` | One-particle and occupation-state zero modes of the open SSH chain at vanishing intracell hopping | **先定范围**　仅研究偏离完全二聚化点时边界零模的劈裂。 |
| [SS-26](../catalog/48_SolidState.toml#L40)<a id="task-ss-26"></a> | proved · [Scherrer](../Coelestis/SolidState/Scherrer.lean) | Scherrer size broadening from a finite stack of equally spaced planes | **先定范围**　先核对非均匀层间距对半高宽的影响。 |
| [SS-39](../catalog/48_SolidState.toml#L48)<a id="task-ss-39"></a> | proved · [DebyeWallerFactor](../Coelestis/SolidState/DebyeWallerFactor.lean) | Debye-Waller factor exp(-2W) for Gaussian thermal displacements | 从热平衡模型推导位移的高斯特征函数。 |
| [SS-43](../catalog/48_SolidState.toml#L50)<a id="task-ss-43"></a> | proved · [PattersonFunction](../Coelestis/SolidState/PattersonFunction.lean) | Patterson function, Wiener–Khinchin identity and Friedel symmetry | **先定范围**　只查连续散射密度下自相关与傅里叶变换的适用条件。 |

### 49 · SolidElectronic（3 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [BS-07](../catalog/49_SolidElectronic.toml#L16)<a id="task-bs-07"></a> | proved · [SlaterKoster](../Coelestis/SolidElectronic/SlaterKoster.lean) | Slater-Koster two-centre tight-binding integrals in terms of direction cosines | 由轨道变换律导出 s–p 方向余弦因子，不重写跳跃定义。 |
| [BS-17](../catalog/49_SolidElectronic.toml#L43)<a id="task-bs-17"></a> | proved · [StarkLadderSpectrum](../Coelestis/SolidElectronic/StarkLadderSpectrum.lean) | Wannier-Stark ladder and Bloch oscillations of a tight-binding chain in a uniform field: spectrum E_n =… | **先定范围**　只查加入次近邻跃迁后的阶梯谱或反例。 |
| [BS-54](../catalog/49_SolidElectronic.toml#L62)<a id="task-bs-54"></a> | proved · [PeriodicDilationVirial](../Coelestis/SolidElectronic/PeriodicDilationVirial.lean) | Finite-mode periodic dilation virial stress | 先构造满足粒子数约束的可微膨胀路径。 |

### 50 · DefectsDiffusion（4 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [DD-08](../catalog/50_DefectsDiffusion.toml#L17)<a id="task-dd-08"></a> | proved · [InterstitialDiffusion](../Coelestis/DefectsDiffusion/InterstitialDiffusion.lean) | Interstitial diffusion: D from interstitial jump frequencies and site geometry (bcc octahedral sites) | 从长时间均方位移极限推出扩散系数，先核对跳跃独立性。 |
| [DD-10](../catalog/50_DefectsDiffusion.toml#L21)<a id="task-dd-10"></a> | proved · [TracerCorrelation](../Coelestis/DefectsDiffusion/TracerCorrelation.lean) | Tracer correlation factor f = (1 + <cos theta>)/(1 - <cos theta>) under geometric lag correlations | **先定范围**　核对跳长不恒定时相关因子还需要哪些矩条件。 |
| [DD-11](../catalog/50_DefectsDiffusion.toml#L22)<a id="task-dd-11"></a> | proved · [LatticeRandomWalkDiffusion](../Coelestis/DefectsDiffusion/LatticeRandomWalkDiffusion.lean) | Arrhenius form of vacancy self-diffusion D = (1/6) f a^2 z nu exp((S_f+S_m)/k) exp(-(H_f+H_m)/kT) | 只推导空位浓度的温度依赖，关联因子交 DD-10。 |
| [DD-12](../catalog/50_DefectsDiffusion.toml#L23)<a id="task-dd-12"></a> | proved · [BrouwerPowerLaws](../Coelestis/DefectsDiffusion/BrouwerPowerLaws.lean) | Kroger-Vink defect equilibria: mass action plus charge neutrality gives Brouwer power laws in oxygen… | 选一种未覆盖的氧化区间，核对电中性和主导缺陷的相容性。 |

### 51 · PhaseTransformations（4 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [PT-05](../catalog/51_PhaseTransformations.toml#L14)<a id="task-pt-05"></a> | proved · [BraggWilliams](../Coelestis/PhaseTransformations/BraggWilliams.lean) | Bragg-Williams mean-field order-disorder: self-consistency equation, critical temperature and continuous… | BraggWilliamsGlobalMin 已写低温正有序解的全局极小性。先核对正根唯一性，若已有则转向临界指数的渐近等式。 |
| [PT-11](../catalog/51_PhaseTransformations.toml#L20)<a id="task-pt-11"></a> | proved · [CahnHilliardInterface](../Coelestis/PhaseTransformations/CahnHilliardInterface.lean) | Cahn-Hilliard square-gradient free energy: tanh interface profile and interfacial tension 2 int sqrt(kappa… | 从能量一阶变分推出 Euler–Lagrange 方程，再核对连接 ±1 的剖面中 tanh 解的最优性。 |
| [PT-12](../catalog/51_PhaseTransformations.toml#L21)<a id="task-pt-12"></a> | proved · [CahnHilliardEnergy](../Coelestis/PhaseTransformations/CahnHilliardEnergy.lean) | Cahn-Hilliard equation conserves mass and is an H^-1 gradient flow: free energy is non-increasing | CahnHilliardProjectedFlux 已有投影估计。只核对弱解的能量耗散推导，与 MK-50 的投影问题分开。 |
| [PT-21](../catalog/51_PhaseTransformations.toml#L30)<a id="task-pt-21"></a> | proved · [QuasichemicalApproximation](../Coelestis/PhaseTransformations/QuasichemicalApproximation.lean) | Guggenheim quasichemical approximation for a binary lattice mixture: unique admissible pair fraction,… | 由平衡配对分数推导 Guggenheim 自由能闭式，先核对零相互作用极限。 |

### 52 · Elasticity（6 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [EA-06](../catalog/52_Elasticity.toml#L15)<a id="task-ea-06"></a> | proved · [GriffithCriterion](../Coelestis/Elasticity/GriffithCriterion.lean) | Griffith criterion: crack growth when the released elastic energy exceeds 2 gamma, sigma_f = sqrt(2 E… | 先核对由弹性边值问题得到能量释放率的步骤。 |
| [EA-08](../catalog/52_Elasticity.toml#L17)<a id="task-ea-08"></a> | proved · [BurgersLiftedFrank](../Coelestis/Elasticity/BurgersLiftedFrank.lean) | Burgers vector: closure failure is a lattice vector, conserved along a line and summing to zero at nodes… | 从具体晶格构造闭路和位移差，单割线跳跃由 EA-55 核对。 |
| [EA-10](../catalog/52_Elasticity.toml#L22)<a id="task-ea-10"></a> | proved · [PeierlsMatchedStress](../Coelestis/Elasticity/PeierlsMatchedStress.lean) | Peierls-Nabarro model: arctan core solves the PN integral equation; Peierls stress exponentially small in… | 只查外应力下位错芯松弛的修正。 |
| [EA-30](../catalog/52_Elasticity.toml#L55)<a id="task-ea-30"></a> | proved · [IsotropicEnergyVariation](../Coelestis/Elasticity/IsotropicEnergyVariation.lean) | Integrated first variation of the isotropic Lamé energy with body work | **先定范围**　IsotropicEnergyVariation 已写驻值与一阶变分的等价。只做容许扰动空间和弱形式的边界项。 |
| [EA-55](../catalog/52_Elasticity.toml#L34)<a id="task-ea-55"></a> | proved · [EdgeDislocationDisplacementJump](../Coelestis/Elasticity/EdgeDislocationDisplacementJump.lean) | Burgers displacement jump across the edge-dislocation branch cut | **先定范围**　EdgeDislocationDisplacementJump 已写单割线跳跃、连续性和应力。仅核对绕位错闭路的 Burgers 积分。 |
| [EA-58](../catalog/52_Elasticity.toml#L68)<a id="task-ea-58"></a> | proved · [OrowanTaylor](../Coelestis/Elasticity/OrowanTaylor.lean) | Orowan equation and Taylor hardening | 核对随机森林位错的平均间距如何推出密度平方根标度。 |

### 53 · SoftMatter（10 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [PS-03](../catalog/53_SoftMatter.toml#L12)<a id="task-ps-03"></a> | imported-statement-extended · 见目录 `from` | Multicomponent Flory-Huggins: sufficient second-order condition for a strict local minimum at a stationary… | 从自由能极小性推出受约束驻值条件。 |
| [PS-12](../catalog/53_SoftMatter.toml#L31)<a id="task-ps-12"></a> | proved · [PhantomJunctionRelaxation](../Coelestis/SoftMatter/PhantomJunctionRelaxation.lean) | Affine and phantom network models of rubber elasticity: shear modulus nu k T (affine) and (1 - 2 / f) nu k… | PhantomProjectedShear 已有投影剪切计算。只从微观链模型推导输入的二阶矩。 |
| [PS-16](../catalog/53_SoftMatter.toml#L43)<a id="task-ps-16"></a> | proved · [AsakuraOosawaOverlap](../Coelestis/SoftMatter/AsakuraOosawaOverlap.lean) | Asakura-Oosawa depletion interaction (ideal-depletant model): work -Pi V_overlap, plate overlap and the… | 核对非理想聚合物对二体耗尽作用的首项修正。 |
| [PS-40](../catalog/53_SoftMatter.toml#L51)<a id="task-ps-40"></a> | proved · [HelfrichClosedAtlas](../Coelestis/SoftMatter/HelfrichClosedAtlas.lean) | Curvature energy and angle-defect transfer for a finite closed Helfrich atlas | **先定范围**　只查从闭曲面剖分推出顶点角条件。 |
| [PS-41](../catalog/53_SoftMatter.toml#L52)<a id="task-ps-41"></a> | proved · [HelfrichEdgeTransport](../Coelestis/SoftMatter/HelfrichEdgeTransport.lean) | Frame-based edge cancellation and curvature energy for Helfrich patches | **先定范围**　只查从相邻参数化推出公共边标架反向关系。 |
| [PS-42](../catalog/53_SoftMatter.toml#L53)<a id="task-ps-42"></a> | proved · [HelfrichMovingFrame](../Coelestis/SoftMatter/HelfrichMovingFrame.lean) | Helfrich Gaussian energy from moving-frame density and matched patch data | **先定范围**　只查局部曲率密度在换标架下的不变性。 |
| [PS-45](../catalog/53_SoftMatter.toml#L50)<a id="task-ps-45"></a> | proved · [HelfrichPatchStokes](../Coelestis/SoftMatter/HelfrichPatchStokes.lean) | Stokes curvature identity for a regular Helfrich patch | **先定范围**　只查单片带分段光滑边界时的角点贡献。 |
| [PS-54](../catalog/53_SoftMatter.toml#L74)<a id="task-ps-54"></a> | proved · [FrankFrameBoundary](../Coelestis/SoftMatter/FrankFrameBoundary.lean) | Frank elastic free energy (step: saddle-splay boundary flux on a Cartesian box for twice-differentiable… | **先定范围**　FrankSaddleSplayCompactVariation 已写紧支撑扰动下积分不变性。只做边界非零扰动的通量差。 |
| [PS-63](../catalog/53_SoftMatter.toml#L75)<a id="task-ps-63"></a> | proved · [DebyeFormFactor](../Coelestis/SoftMatter/DebyeFormFactor.lean) | Debye form factor of the ideal Gaussian chain: continuum integral, long-chain limit, Guinier law and… | 从高斯链增量分布导出特征函数。 |
| [PS-72](../catalog/53_SoftMatter.toml#L55)<a id="task-ps-72"></a> | proved · [PercusYevickParentAssembly](../Coelestis/SoftMatter/PercusYevickParentAssembly.lean) | Wertheim-Thiele solution of the Percus-Yevick equation for hard spheres (step: core polynomial and… | **先定范围**　PercusYevickBaxterFactorization 和 PercusYevickEquationOfState 已写因式分解与压力公式。只核对由闭合关系推出 Baxter 系数的步骤。 |

### 54 · MaterialsResponse（8 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [MR-01](../catalog/54_MaterialsResponse.toml#L10)<a id="task-mr-01"></a> | proved · [ClausiusMossotti](../Coelestis/MaterialsResponse/ClausiusMossotti.lean) | Clausius-Mossotti relation (eps_r - 1)/(eps_r + 2) = N alpha / (3 eps_0) from the Lorentz local field | **先定范围**　ClausiusMossotti 已写立方对称下的局域场抵消。只核对破坏立方对称后该抵消是否仍成立。 |
| [MR-09](../catalog/54_MaterialsResponse.toml#L19)<a id="task-mr-09"></a> | proved · [SpinWave](../Coelestis/MaterialsResponse/SpinWave.lean) | Spin waves: ferromagnetic magnon dispersion and the Bloch T^(3/2) law | SpinWave 已写 Bloch 积分和磁振子密度。只估计晶格色散替换为二次色散的误差。 |
| [MR-14](../catalog/54_MaterialsResponse.toml#L24)<a id="task-mr-14"></a> | proved · [PNJunction](../Coelestis/MaterialsResponse/PNJunction.lean) | Ideal p-n junction: built-in potential (kT/q) ln(N_A N_D / n_i^2) and Shockley diode law J = J_s… | 从耗尽区 Poisson 方程导出电势及匹配条件。 |
| [MR-20](../catalog/54_MaterialsResponse.toml#L30)<a id="task-mr-20"></a> | proved · [LandauMidpointEndpoint](../Coelestis/MaterialsResponse/LandauMidpointEndpoint.lean) | Landau diamagnetism of a free-electron gas: chi_L = -chi_P / 3 in the weak-field degenerate limit | 核对有限温度下对振荡项求导的交换条件。 |
| [MR-27](../catalog/54_MaterialsResponse.toml#L39)<a id="task-mr-27"></a> | proved · [LandauPhaseAverage](../Coelestis/MaterialsResponse/LandauPhaseAverage.lean) | Landau one-third factor under uniform phase averaging | 只核对相位平均假设的来源，与 MR-20 的求导问题分开。 |
| [MR-36](../catalog/54_MaterialsResponse.toml#L47)<a id="task-mr-36"></a> | proved · [DemagnetizingFactors](../Coelestis/MaterialsResponse/DemagnetizingFactors.lean) | Demagnetizing factors of an ellipsoid: sum rule N_a + N_b + N_c = 1 and sphere value 1/3 | 从椭球内部磁势推出退磁系数积分表示。 |
| [MR-37](../catalog/54_MaterialsResponse.toml#L48)<a id="task-mr-37"></a> | proved · [DrudeDielectric](../Coelestis/MaterialsResponse/DrudeDielectric.lean) | Drude dielectric function: plasma edge, transparency at high frequency and total reflection below omega_p | DrudeDielectric 已写运动方程、电导率及介电函数关系。只做非单位背景介电常数下的等离子边。 |
| [MR-43](../catalog/54_MaterialsResponse.toml#L44)<a id="task-mr-43"></a> | proved · [ShockleyQueisserBandGapDerivative](../Coelestis/MaterialsResponse/ShockleyQueisserBandGapDerivative.lean) | Shockley-Queisser detailed-balance limit (step: fixed-voltage right derivative with respect to the band… | **先定范围**　先对照 MR-15 的双侧导数，若已覆盖则仅核对最优电压随阈值变化的条件。 |

### 55 · Microstructure（13 条）

| 目录 | 基线状态与已有源码 | 理论 | 志龙只核对或补充这一项 |
|---|---|---|---|
| [MK-03](../catalog/55_Microstructure.toml#L12)<a id="task-mk-03"></a> | proved · [ZenerGrowth](../Coelestis/Microstructure/ZenerGrowth.lean) | Diffusion-controlled precipitate growth: radius or thickness proportional to sqrt(D t) | 先核对移动边界扩散解能否支持给定的线性梯度近似。 |
| [MK-06](../catalog/55_Microstructure.toml#L15)<a id="task-mk-06"></a> | proved · [BoundaryMobility](../Coelestis/Microstructure/BoundaryMobility.lean) | Grain-boundary mobility from rate theory: velocity M P, with M from thermally activated atomic jumps | 从跃迁态速率推导正逆跳跃频率差，复用 RT-05。 |
| [MK-07](../catalog/55_Microstructure.toml#L16)<a id="task-mk-07"></a> | proved · [ParabolicGrainGrowth](../Coelestis/Microstructure/ParabolicGrainGrowth.lean) | Parabolic grain growth d^2 - d_0^2 = k t from curvature-driven boundary migration | 只核对曲率驱动力的来源，迁移率留给 MK-06。 |
| [MK-09](../catalog/55_Microstructure.toml#L18)<a id="task-mk-09"></a> | proved · [CurvatureDrivenMotion](../Coelestis/Microstructure/CurvatureDrivenMotion.lean) | Curvature-driven interface motion v = M gamma kappa; a circular grain shrinks as R^2 = R_0^2 - 2 M gamma t | VonNeumannMullins 已写面积变化与边数关系。只核对非等角三重点的修正项。 |
| [MK-10](../catalog/55_Microstructure.toml#L19)<a id="task-mk-10"></a> | proved · [LSWCoarsening](../Coelestis/Microstructure/LSWCoarsening.lean) | Lifshitz-Slyozov-Wagner coarsening: single-particle growth rate and conditional mean-radius cube law | 核对临界半径立方律如何从粒径分布演化得到。 |
| [MK-13](../catalog/55_Microstructure.toml#L26)<a id="task-mk-13"></a> | proved · [AllenCahn](../Coelestis/Microstructure/AllenCahn.lean) | Allen-Cahn equation as L^2 gradient flow of the Ginzburg-Landau energy: energy decreases, tanh standing wave | 核对 Allen–Cahn 局部解的存在性，勿重复本地比较原理和界面跟踪。 |
| [MK-17](../catalog/55_Microstructure.toml#L38)<a id="task-mk-17"></a> | proved · [IvantsovReducedProfile](../Coelestis/Microstructure/IvantsovReducedProfile.lean) | Ivantsov solution: a paraboloid of revolution growing steadily into an undercooled melt has an isothermal… | 只查二维抛物线界面的扩散解。 |
| [MK-19](../catalog/55_Microstructure.toml#L40)<a id="task-mk-19"></a> | proved · [DiffusionalCreepBVP](../Coelestis/Microstructure/DiffusionalCreepBVP.lean) | Nabarro-Herring creep: lattice vacancy diffusion gives a strain rate proportional to sigma Omega D_v / (k… | 核对三维等轴晶粒几何对蠕变系数的影响。 |
| [MK-22](../catalog/55_Microstructure.toml#L43)<a id="task-mk-22"></a> | proved · [GrooveSelfSimilarUnique](../Coelestis/Microstructure/GrooveSelfSimilarUnique.lean) | Mullins thermal grooving by surface diffusion: the linearized groove profile is self-similar with width… | GrooveKernelProfile、GrooveKernelMass 和 GrooveSelfSimilarUnique 已覆盖表面扩散剖面。只做蒸发凝结机制下的相似尺度。 |
| [MK-30](../catalog/55_Microstructure.toml#L56)<a id="task-mk-30"></a> | proved · [GrooveEnergyUniqueness](../Coelestis/Microstructure/GrooveEnergyUniqueness.lean) | Energy uniqueness for half-line surface diffusion | **先定范围**　只查半直线能量唯一性所需的无穷远边界条件，避免重做 MK-22。 |
| [MK-47](../catalog/55_Microstructure.toml#L60)<a id="task-mk-47"></a> | proved · [SoluteDrag](../Coelestis/Microstructure/SoluteDrag.lean) | Cahn solute drag for the interpolation formula αv/(1 + β²v²): maximum α/(2β) and multivalued velocity for… | 从溶质输运模型核对低速极限，勿重复插值函数求极值。 |
| [MK-50](../catalog/55_Microstructure.toml#L33)<a id="task-mk-50"></a> | proved · [CahnHilliardProjectedFlux](../Coelestis/Microstructure/CahnHilliardProjectedFlux.lean) | Projected Cahn–Hilliard flux estimate on an interval | **先定范围**　只查区间投影估计在多维区域的推广，不重做 PT-12 的耗散。 |
| [MK-52](../catalog/55_Microstructure.toml#L61)<a id="task-mk-52"></a> | proved · [AllenCahnBarrierScopeClosed](../Coelestis/Microstructure/AllenCahnBarrierScopeClosed.lean) | Scope-closed Allen–Cahn interval and spherical barrier comparison | 本地 MK-14 负责界面跟踪。仅核对尖锐界面极限所需的初值与时间范围。 |
