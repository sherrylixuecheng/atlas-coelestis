# 许可未明确的物理命题候选审阅

这份清单把筛查表中许可证为空、`NOASSERTION`、`unknown` 或明确保留再利用权利的来源，按物理科学相关性重新整理。它服务于后续由 Atlas 独立重写定义、命题和证明。来源代码没有复制到仓库。链接固定到筛查时记录的提交或发布版本，读者需要同时查看 `census/survey/screen-merged.csv` 中的证据字段。

截至本次清查，筛查表有 745 个许可证元数据为空或不明确的唯一仓库。按理由中出现的物理科学线索、已有审阅报告和本地源码快照筛出 115 个候选或相邻项目，其中 13 个已经进入 `docs/scientific-candidate-declarations.csv` 的声明索引，102 个仍只有仓库级线索或尚未完成声明级审阅。其余 630 个尚未完成物理命题级查阅，当前只有元数据筛查、明确排除理由或重复记录。这里的 115 是审阅范围，不是 115 条已成立的科学定理。大量仓库最后会因没有物理命题、只含数学辅助结果、重复 Atlas 条目或只有 `sorry` 而被排除。

## 已有声明级索引

下列来源已有本地源码快照和声明定位，完整清单见 [科学命题候选索引](scientific-candidate-index.md) 与 [声明 CSV](scientific-candidate-declarations.csv)。这些条目的证明状态仍是“候选”，不能直接收入目录。

| 来源 | 目前可提取的物理方向 | 主要限制 |
| --- | --- | --- |
| `DavidLoweOKC/Faith-Thru-Physics-Lean-4-` | 裸 Cornell 势的正半轴驻点排除 | 只涉及势函数，不含完整 Hamiltonian、角动量或谱问题 |
| `fiveturnll/alternating-coulomb-results` | 有限周期逆平方单元的均匀构型能量极小 | 单元、截断和密度阈值必须独立重建 |
| `lazyoracle/isotropic-grover-proof` | 各向同性误差下 Grover 平均成功率 | 目标声明依赖额外积分公理 |
| `navindutta/yang-mills-lean4` | Bessel 界、聚合物权重和 Kotecký–Preiss 条件 | 这是格点聚合物展开管线，不是质量隙证明 |
| `CXY-one/hf-kinetic` | 特定 Hartree–Fock / Hubbard 二聚体的壳层极小与动能界 | 原始文件没有公共再许可；vendor 中的 Fei 文件需单独溯源 |
| `hypernumbernet/double-spacetime-lean` | 替代 DST 模型中的力函数、壳层和 Dirac 方程代数 | 这是一个规定了力公式的替代模型，不能标成标准物理定律 |
| `xaviercallens/SocrateAI-Scientific-QuantumComputing` | 反铁磁三角能量界、暗态泄漏、Steane 码距离与对易 | 部分模块含条件性硬件或额外公理，来源无再利用许可 |
| `leanhnhe091221-boop/explicit-linear-system-game-formalization` | 有限非局域游戏中量子值小于一、交换算子值为一的候选 | 需要按声明检查策略、值函数和依赖闭包 |
| `PavelShestun/LeSca` | Ising 对称、Gibbs 归一化和标度关系恒等式 | 标度关系只由指数参数化推出，并非微观模型推导 |
| `Youjack/thermodynamics.lean` | Kelvin/Clausius 蕴含、Carnot 效率界 | 第二定律和可逆过程以自定义假设给出，尚未做公理审计 |
| `w-o-lambert/thermodynamics-alpha` | Clapeyron、Joule–Thomson、Kirchhoff、Gibbs–Helmholtz、van ’t Hoff、Gibbs–Duhem 和理想混合熵 | 关系式多由 `...At` 假设直接包装，物理条件需要逐条核对 |
| `vladimirberestnev0-droid/NavierStokesMathlib` | 能量平衡、Poincaré 估计和涡量耗散候选 | 许多端点建立在预设 PDE 和正则性假设上，尚未证明 Navier–Stokes 正则性 |
| `d3lefts/d3lefts` | GHZ 测量的 Bayes 最优与物理 POVM 比较 | 许可证和 `ComplexPOVMOptimal` 闭包均待确认 |
| `Logic1311/balanced-crn-molecularity` | SIS 阈值、质量作用边界和全局排除条件 | 反应网络与弱可逆性假设尚未逐声明核对 |
| `xyzw/tsga_sdft` | 条件性 Levy–Lieb 凸性、自旋消去、库仑伸缩和局域自旋密度近似接口 | 代码把定位、可表象性和 trial family 作为输入，不能升级成 DFT 完整定理 |
| `peterdeceuster5-afk/PhotonSoul` | 变分 Maxwell 型候选 | 来源没有再利用许可，Lean 验证尚未完成 |

## 已有源码审阅报告中的物理候选

这些项目有独立审阅报告或固定源码快照，但尚未进入声明 CSV。这里记录足够开始独立证明的命题方向，完整证明代码和原始源码仍留在审阅证据目录中。

| 来源和固定提交 | 候选命题与边界 | 当前状态 |
| --- | --- | --- |
| [`academiccomeback/diffraction-twins`](https://github.com/academiccomeback/diffraction-twins/tree/feeb5ca578b8126bb53a686aaabafe898a099884) | 有限 mask、Fourier signature 和 connectivity 下的衍射/输运不可辨识性 | 有源码线索；项目 Lean 代码的许可未找到，实验和大闭包未审计 |
| [`LeoLam233/square-lattice-ising-susceptibility`](https://github.com/LeoLam233/square-lattice-ising-susceptibility/tree/143b0110f01b318771e07797ef8e38a6a686f833) | 各向同性响应和 susceptibility 识别，依赖周期展开、边界值和 GHS 前提 | MIT 只覆盖明确标出的旧文件，主桥接文件许可范围未解决 |
| [`DrJayYuan/prime-power-quantum-mixing`](https://github.com/DrJayYuan/prime-power-quantum-mixing/tree/7677b7cee5c07c74b1f599ca963feb5c5b873142) | 有限路径上的 schedule moment 到 uniform readout 的条件性谱约化 | 一般采样构造未完成，许可未找到 |
| [`GhoulRabbit/optical-roughness`](https://github.com/GhoulRabbit/optical-roughness/tree/efe2d34bc8d891ecbecd69067926cf7fabc018fe) | Bargmann 归一化 entire function 的 integrated squared roughness 下界及等号类 | 有具体源码行号；许可未找到，未构建 |
| [`eprnn/thermal-private-information`](https://github.com/eprnn/thermal-private-information/tree/c6e949ecfa468e0ebb16ff807d7f4c725e82f4ea) | 特定热信道一用 private witness 和在四个积分下界前提下的 coherent-information 零值 | `RIGHTS.md` 明确保留权利；不能复制或导入 |
| [`eprnn/quasar-proper-motion-helicity`](https://github.com/eprnn/quasar-proper-motion-helicity/tree/755fd26f7889809bbae1faf801de663a30b5fd68) | 公共相位和实 helicity kernel 下的有限模协方差不变性 | 只能分发，未授予源码再利用许可 |
| [`aenictusGitHub/mixed-spin-anticoherence`](https://github.com/aenictusGitHub/mixed-spin-anticoherence/tree/0ee5b5b795c791b81b93cb12da03ea74472cfaa0) | 对称 spin-​N/2 矩阵、CPTP、SU(2) 协变映射下的二体 fidelity 单调性 | 物理命题已定位，源码许可未找到，未编译 |
| [`Hona/quantum-cava-hrtp-paper`](https://github.com/Hona/quantum-cava-hrtp-paper/tree/9dbb87125bdb1ac581bcdd56c0e953d) | RCCX 相位表与控制位 XOR 的有限恒等式 | 没有完整 unitary 语义或优化器正确性；固定版本以筛查表为准 |
| [`erfano1991/math-physics-preprints`](https://github.com/erfano1991/math-physics-preprints/tree/2ca6f3b6f13bd314564ad48867f4da88ffcad835) | POVM、Bloch/state exclusion、lossy qubit 和 spin-Wigner 的物理定义 | Zenodo 的 CC-BY 许可不能扩展到整个 Lean 仓库 |
| [`EskimoAI/warpfactory-energy-cone-certificates`](https://github.com/EskimoAI/warpfactory-energy-cone-certificates/tree/0ef4b5fc419963099dc43b233120ecdab920a4ff) | 有限应力张量的未来锥凸性、离轴零向量反例和 WEC 充分条件 | 仅是正交标架中的代数证书，不是曲率方程或 Einstein 解；无许可 |
| [`godot-attendant/myers-perry-volume-bounds`](https://github.com/godot-attendant/myers-perry-volume-bounds/tree/7cbf3656f170c2998f1d13c4548779bb744b2330) | Myers–Perry 固定电荷热力学体积比较符号的分类 | 依赖显式 ADM、面积、温度和角动量输入，根目录无许可 |
| [`HKS24-sys/Photon-Lean`](https://github.com/HKS24-sys/Photon-Lean/tree/0328afe2be6a542d0194338da977efc88ba71d23) | Lorentz 六维 Hodge 平方、自对偶嵌入及有限 boost 对易二形式分类 | 许可证只允许阅读、验证和引用，禁止再分发 |
| [`joesen88/UNIQUANT-Lab-Navier`](https://github.com/joesen88/UNIQUANT-Lab-Navier/tree/32503720f1ca4a70b071526565527f9d23b4fed7) | 离散阻尼 flip 模型的 laminar shear contraction | 只是整数模型的收缩因子，不是三维非线性 Navier–Stokes；缺少被引用的许可证正文 |
| [`jprmemgpt/YangMills`](https://github.com/jprmemgpt/YangMills/tree/f7765c4d73baf36357d246662e2a93e1238d6e68) | 在 OS 正性、半群、RG 常数和指数聚类等输入下的质量隙推导框架 | 结论高度条件化，缺少许可，不能称为 Clay 问题的证明 |
| [`JWang226/Cloning`](https://github.com/JWang226/Cloning/tree/cb7b0df616294bd0729dd1ad693421739f01fd0b) | 正矩阵平方根、迹估计和连续 matrix fidelity | Physlib notice 不覆盖原创 Lean；克隆最优性 headline 未由选定声明推出 |
| [`lufreitas0000/bosonize-lean`](https://github.com/lufreitas0000/bosonize-lean/tree/1f6df0d1793ced1697088c0205364c8735ed6b00) | 有限占据 Fock 空间的 creation/annihilation、number/parity 与 hopping | 与 Atlas MB-02 的有限 CAR 可能重叠，不能外推到连续 bosonization；无许可 |
| [`punnerud/movement-lean`](https://github.com/punnerud/movement-lean/tree/6636f6ae003176f5b53284f27b5c04b7dfaaa29c) | 假设色散关系后的群速度与相速度不等式 | guide modes 和 cutoff 推导未形式化，许可未建立 |
| [`Qamarbajwa/yang-mills-lean4-papers`](https://github.com/Qamarbajwa/yang-mills-lean4-papers/tree/842ad77dd6355d5df2009f3205320c12e69e491f) | 有限谱相关函数候选 | 文件头提到 Apache，但缺少完整 LICENSE/NOTICE，不能直接重用 |
| [`Quantum4242/anisotropic-flatband-cls`](https://github.com/Quantum4242/anisotropic-flatband-cls/tree/615f089bfe1edee5b91b226dd2db2d27ecd86baf) | 35 站点支撑上的本征态条件 | 必须单独核对支撑外方程；已有 blocked 记录 |
| [`Quantum4242/arctan-flatband-criticality`](https://github.com/Quantum4242/arctan-flatband-criticality/tree/8057d4dbc4535c411e52a9aaae0e8c6b6b6303d1) | 各向异性 arctan 纤维的 ℓ2 阈值 | 与同作者另一平带模型的等价性未核对，许可未建立 |
| [`nicholaskouns-create/bi-a7-semimetal-proofs`](https://github.com/nicholaskouns-create/bi-a7-semimetal-proofs/tree/2f80c88764be53c16fd25206595ef33215686280) | 变分不等式和铋 A7 晶胞/L 点重叠候选 | 物理还原与 Lean 声明未连接，固定版本声明 all rights reserved |
| [`Vilin97/breden-swift-hohenberg-lean`](https://github.com/Vilin97/breden-swift-hohenberg-lean/tree/b14e1494288b00b2cd4d9f0fd6a9db61bd44b650) | Swift–Hohenberg 驻态 PDE 结果 | 方程、边界和解存在性待逐声明核对，许可未找到 |
| [`vladdiethecoder/photon-fdtd`](https://github.com/vladdiethecoder/photon-fdtd/tree/867343c38e95654f5f9d123ad6d3cb9ea07bd192) | Yee 离散电磁能量目标 | 边界与更新条件未核对，许可未找到 |
| [`tryggth/incommensurate-cut`](https://github.com/tryggth/incommensurate-cut/tree/eb2802b77a9f27b2275b3022be0b30ef1d95f397) | 有限 Hermitian Cayley step 的切分概率变化和 Pauli 界 | 需以筛查表中的固定提交为准，未在本批次重复编译 |
| [`wild8highlander/choptuik_ac_bc`](https://github.com/wild8highlander/choptuik_ac_bc/tree/e8633352bca66200649e4adb56ad0ba8dd47f9a4) | 指定回声模型和正扰动下的标度关系 | 根许可只允许阅读、署名和评论摘录，没有一般再分发权 |
| [`wild8highlander/navier-stokes-b`](https://github.com/wild8highlander/navier-stokes-b/tree/67af0068342db8cb4312782e10748e431df24c09) | README 的全局正则性主张 | 专有许可禁止复制，且科学证明范围未审计 |
| [`xaviercallens/OpenAI-NSE-Epistemic-Audit`](https://github.com/xaviercallens/OpenAI-NSE-Epistemic-Audit/tree/4e7625798da5e4105873c1ef95f8014bb9f53026) | 有限速度 BGK 平衡熵极小与单步熵减 | CC-BY/MIT 适用范围需确认，连续 Boltzmann 结论不能由此推出 |
| [`tejasvi/surface-code-threshold-bounds`](https://github.com/tejasvi/surface-code-threshold-bounds/tree/a9a6e37cf6d054ce9c2396470353335aef5778d3) | 平面码 ML 解码概率单调性和有误差包络时的阈值转移 | Lean 代码有 Apache-2.0，文档另有 CC-BY；不属于无许可源码，但应保留在许可边界清单 |
| [`umpolungfish/yang-mills-lean4`](https://github.com/umpolungfish/yang-mills-lean4/tree/6275cf107726736268d2aae09993cdc2188b320f) | 有限体积 Wilson transfer Doob kernel 的谱隙定理 | 根目录 Apache-2.0；结论是有限体积条件结果，不是一般质量隙 |

## 仓库级候选，尚未完成声明定位

以下仓库在筛查记录中出现了物理命题线索，但本地证据还不足以写出可独立重证的完整命题。它们进入“待声明级审阅”队列，而不是直接进入科学命题索引：

`abdulrahimiqbal/KerrFormalization`, `AmritJoseph/Classical-Mechanics-Lean`, `bochencs/opb-p5-hubbard-linear-scaling-lean4`, `bochencs/opb-p50-lean-taylor-55`, `CAIMEOX/QuantumCapacity`, `chang233333/entanglement-assisted-zero-error-capacity`, `chlorogenic/kinetic-control-bounds`, `choi-hj1/Euler_Nonuniqueness`, `Cloudhabil/TMMSL`, `cmu-21-321/project-boltzmann-distribution`, `DavidFox998/navier-stokes`, `DrJayYuan/prime-power-quantum-mixing`, `flyryan/three-body-lean`, `GhoulRabbit/optical-roughness`, `hxrts/stat-mech`, `lispc/kepler-conjecture-lean4`, `liusr53/phase-retrieval-counterexamples`, `pcrossi/qgd`, `phasetr/ising-model`, `Qamarbajwa/yang-mills-lean4`, `seanwevans/PrimeTensor-NS`, `SNAPKITTYWEST/topological-quantum-computer`, `zhongganpage/lean-formalization-generic-no-flat-band-conjecture`, `zhuanxv-G/MolecularDynamicsFormalization`。

它们的固定提交、仓库入口、筛查理由和许可证字段都在 [screen-merged.csv](../census/survey/screen-merged.csv)。这一步没有把 README 的科学宣传语当成定理，也没有把仓库标题当成物理结果。

## 已审阅但应排除或合并的项目

`0thernes/glitchling-jam`、`BillWang7/lean_physics_project`、`Cloudhabil/Paritas`、`hirunation/finish_navier_stokes`、`jihadalaasmi-svg/CPU-Consciousness`、`ken-okabe/8bit-theory`、`LucaDiMauro96/Delta-Logic-Lean4`、`MAGNAKA-DIBA-MBOUDY/magnaka_ns3d`、`praxisfoundry001/life-from-chemistry`、`SNSFT/Substrate-Neutral-Structural-Foundation-Theory-SNSFT`、`uuidna/qpu` 等已被审阅为没有可定位的独立物理 Lean 命题、只有数学或程序不变量、使用未受控公理，或属于受限许可来源。它们保留在筛查表中，避免重复清查。

`betterfuture2030/yang-mills-lean`、`Apsiape/configuration-lamps`、`xaviercallens/OpenAI-NSE-Epistemic-Audit`、`Quantum4242/anisotropic-flatband-cls` 等与 Atlas 已有条目或其他候选存在重叠，先做命题级等价和假设比较。不能因为主题相近就新增目录条目。

## 证明前的统一门槛

后续每个候选都需要先确认固定版本和文件级许可，再从原文件中抽取最小声明闭包。然后独立重写 `CoelestisStatements/` 中的命题，明确有限维、边界、正则性、可表象性、概率律、外部数值证书和模型定义等假设。只有声明经过科学审阅、独立证明通过 Lean 构建和 comparator 后，才进入 Atlas 目录。源码没有许可时只保留本清单中的事实和链接，不复制证明文本。

本次工作没有执行这些仓库的完整 Lean 构建，也没有把任何候选标为 `proved`。本地源码快照的存在只说明审阅证据被保存，不能替代许可确认、Linux 沙箱比较器或人工科学核对。
