# 密度泛函理论 · 已有证明与待形式化的文献结果

本轮对照了 [DFT 目录](../../catalog/05_DFT.toml)、相关跨学科条目和仓库中的 lean_dft 声明。格点反例已编为 DF-02.4、DF-02.5、DF-06.3。下表区分另五条已编号的上游结果与留作测试的数值证书。所有新增记录仍待人工科学审核。

## Vendor 中已有、可独立编目的结果

| Lean 声明 | 当前形式化的范围 | 分类 / 与目录的关系 |
|---|---|---|
| `DFT.Lattice.Bridge.HubbardDimer.lieb_hubD_asymmetric_KS` | 对 `t>0` 和 `\|x\|<1` 的非相互作用半填充 dimer，给出密度 `(1+x,1−x)` 的 Lieb 泛函值和一个表示它的 KS 势/基态。 | 已登记为 DF-03.2。它是 `U=0,z=1` 特例，与 DF-03 的 Kohn–Sham 构造相符；不是一个通用的存在性定理。 |
| `DFT.Lattice.Bridge.HubbardDimer.existsUnique_dimerRoot` | 对跃迁参数 `t>0`、排斥 `U≥0`、非均匀内部密度参数 `0<\|x\|<1`，证明物理区间 `\|x\|<z≤1` 内的标量驻点方程恰有一个根。 | 已登记为 DF-05.3。独立的 dimer 唯一性结论；命题名称保留了根方程及物理区间。 |
| `DFT.Lattice.Bridge.HubbardDimer.lieb_hubD_asymmetric` | 对半填充两站点 Hubbard dimer、`t>0` 及 `z∈(\|x\|,1]` 上的驻点，给出 Lieb 约束搜索泛函的显式值，并构造实现密度 `(1+x,1−x)` 的规范固定外势下基态。 | 已登记为 DF-05.4。独立的非对称 dimer 精确泛函/表示定理，是 DF-05 通用结论的具体模型实例但不是重述。它使用与 DF-05.3 相同的驻点方程；与 DF-03.2 合读时后者是 `U=0,z=1` 的参考系统特例。 |
| `DFT.Lattice.Bridge.HubbardDimer.lieb_hubD_asymmetric_benchmark` | 在 `t=1,U=4,x=1/4` 的单一输入下，把泛函值夹在宽度 `10⁻⁶` 的有理区间内。 | 可独立核验的数值证书，但它是 DF-05.4 解析定理的一个实例，不宜与一般公式并列为同等级理论结果。 |
| `DFT.Lattice.KohnSham.staticResponse_dyson` | 在有限格点固定粒子数的零和场空间，若相互作用密度映射与 KS 密度映射可微、局部复现成立，则链式法则给出 `χ = χs + χs fHxc χ`。 | 已登记为 DF-03.3。静态响应 Dyson 关系；DF-15 是时域势唯一性，不能替代该结果。假设是局部可微分支复现，不是对所有格点系统的响应存在性结论。 |
| `DFT.Lattice.KohnSham.staticResponse_xc_kernel` | 在上述零和空间内，若两响应算子可逆，且 Hxc 势可微，则 `fxc = χs⁻¹ − χ⁻¹ − w`。 | 已登记为 DF-03.4。证明调用 DF-03.3，要求在固定势规范的有限维空间内可逆。 |

源文件：[`HubbardDimerAsymmetric.lean`](../../vendor/lean_dft/DFT/Lattice/Bridge/HubbardDimerAsymmetric.lean)、[`HubbardDimerXC.lean`](../../vendor/lean_dft/DFT/Lattice/Bridge/HubbardDimerXC.lean)、[`StaticResponse.lean`](../../vendor/lean_dft/DFT/Lattice/KohnSham/StaticResponse.lean)。其中 `dimerSlope_mono`、`dimerSlope_left`、`dimer_ground_of_rows`、`dimerS_pos`、`dimerTrial_spec` 是证明辅助或状态验证；`dimerXCEnergy_eq`、`hasDerivAt_lieb_hubD`、`hasDerivAt_dimerXCEnergy` 及其 `x=0`、`U=0` 特例支撑 dimer XC 能量/势的推导，宜视后续索引粒度归组，避免把辅助恒等式和同一公式的特例拆成重复理论条目。

## 文献候选与重复性检查

### 1. 对称 Hubbard dimer 的 GOK-EEXX ensemble 能量分岔

Deur 等研究两态（基态与第一激发态）自旋单态 ensemble，权重 `0≤w≤1/2`，在对称外势 `Δvext=0` 下 EEXX 近似 ensemble 能量关于第一格点占据数 `n` 的极小化。Appendix D 的驻点式和判别式见 [arXiv:1803.00291, Appendix D, Eqs. (D.1)–(D.5), pp. 17–18](https://arxiv.org/pdf/1803.00291#page=17)：`w≤1/3` 时对任意排斥强度 `U≥0` 仅有 `n=1` 全局极小；`w>1/3` 时临界 `Ucrit=2t(1−w)/(3w−1)`，`U≤Ucrit` 唯一极小在 `n=1`，`U>Ucrit` 则对称分岔为两个简并极小，中心驻点变成极大。取一般跃迁参数 t>0， `w=1/2` 时阈值为 `U=2t`（同上 Appendix D）。

这是适合作为 GOK/ensemble DFT 的有限维候选理论（catalogue 可新建或扩展相应方向条目）；vendor 当前搜索不到 EEXX/GOK 声明。可行性高：现有 `DFT.Lattice.Bridge.HubbardDimer` 已有四维半填充 Hubbard dimer Hamiltonian、有限维 Rayleigh 能量形式和矩阵代数基础。主要风险是先核对 EEXX 的定义是否正是文中式 (22) 的 Hartree 加 ensemble exact-exchange；分岔结论是近似 ensemble 泛函的极小结构，不是精确 Hubbard 基态定理。若形式化全部 `w`，需避免 `w=1/3` 分母奇点，按文中条件分段陈述。

### 2. 非对称 dimer 的精确频率依赖 XC 响应核

Carrascal 等对两电子、两站点、半填充非对称 Hubbard dimer（`t>0`、排斥 `U`、站点势差 `Δv`）导出精确线性响应。其定义为 `fHXC(ν)=χs⁻¹(ν)−χ⁻¹(ν)`，并给出动态相关项的显式有理式，依赖响应参数 `a,b,νf`；见 [arXiv:1802.09988, Sec. III C, Eqs. (21)–(23), pp. 6–7](https://arxiv.org/pdf/1802.09988#page=6)。作者还说明动态核中的频率极点是恢复第二激发态所必需的（Sec. III C）。

这是独立于 vendor 中 `staticResponse_dyson` 的更具体结果：后者仅是抽象、静态、可微映射的链式法则，既未定义频率响应，也未给出 dimer 谱权重或 kernel。vendor 搜索未发现 Carrascal 核的解析声明。形式化可从现有 `QM.Finite` 谱分解/Kubo 响应和 Hubbard dimer 矩阵出发，先限于非简并基态、有限 `U,t,Δv`，以有限谱和构造的有理式定义 `χ,χs`，再在非极点频率证明核恒等式。难点是复频率/因果极限、极点处的定义、量纲归一化及响应为零时求逆；不应把论文连续频率表达式直接等同于当前静态 `Field →L Field` 结论。

### 3. Hubbard dimer 密度响应的振子强度和规则

[Carrascal 等，式 (11) 与附录 B.1](https://arxiv.org/pdf/1802.09988#page=17) 的记号需要先统一。式 (11) 的谱权重使用占据差 Δn̂，式 (B1)–(B2) 写的是 ρ̂。设 A=(n̂₁−n̂₂)/2，跃迁动能为 T̂。单次跃迁使 A 的本征值改变 ±1，故 [A,[A,H]]=T̂。以 νₘ=(Eₘ−E₀)/(2t) 计，A 的加权谱和为 −⟨T̂/(2t)⟩/2。若换成未折半的 Δn̂=2A，谱和要乘 4。不能将式 (11) 的算符直接代入式 (B2) 而保留原系数。

此项与现有条目有实质重叠，不宜作为新的独立 f-sum 理论命题重复编目。SP-06.1 已给出有限维参考态双重对易子的谱展开；取非简并基态、`A=Δn̂` 即得该谱和的通用形式。RS-07.2 的热 f-sum 覆盖 Gibbs 态，转到零温需要另证极限，并处理基态简并；RS-07.3 也已涵盖热响应的能隙展开。vendor 的 `DFT.Lattice.TDDFT.ForceBalance.sum_sq_eigen` 另已证明一般对称 hopping 矩阵的格点 f-sum 恒等式，dimer 动能关系是其模型实例。CD-10 覆盖 Hubbard dimer 的哈密顿量、基态能量/态及总站点占据算符，但没有单独列出 dimer 的响应权重或动能右端公式。若继续形式化，最合适的是证明 `Δn̂` 双重对易子可化简为 dimer 的 hopping kinetic operator，并将结论记为 SP-06/RS-07 的具体模型推论或测试，而不是新增同级理论命题。所有对照均保持 `Δn̂` 未归一化；用 `Δn̂/2` 会改变等式系数。

### 范围备注

文献候选限于当前检索范围。未找到同名声明无法排除其他库、不同记号或等价表述下已有证明。文献中的已知结论与未解决的科学问题应分开记录。
