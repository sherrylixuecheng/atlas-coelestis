# Partial 条目全量审计 B 组（DF-15–MR-13）

审计依据是当前 `docs/partial-upgrade-triage.md` 的顺序，以及对应 `catalog/*.toml` 的 `status`、`from`、`coverage`、`note` 和 `propositions`。本组覆盖 DF-15 至 MR-13，共 47 条。未改动源代码、catalog、queue 或生成文件。

## 判定口径

- **导入后仍 partial**：有明确 `from` 上游声明或证明，且 catalogue 明确 `coverage="partial"` 或 note 列出未覆盖的理论核心。
- **需新证明**：当前只有局部本地证明或 imported-statement，缺少主命题证明链，不能由现有导入直接闭合。
- **信息不足**：catalogue 给出来源/状态，但没有足够 scope 或本地覆盖信息支持安全升级判断。
- **可直接导入**：上游声明覆盖条目主命题且无实质性 scope 缺口。本组没有达到这一标准的条目。

## 逐项结果

| ID | 当前状态 | 分流 | 证据与结论 |
|---|---|---|---|
| DF-15 | imported-improved | 导入后仍 partial | catalog/05_DensityFunctional.toml 的 `from` 与 propositions 存在，note 限定 lattice TDDFT/Runge–Gross 版本，连续时空与一般 v-representability 未闭合。 |
| DF-18 | imported-improved | 导入后仍 partial | `from` 指向 Harriman 构造，note 将 admissible density 与有限构造作为输入，未覆盖一般 representability 条件。 |
| DF-25 | imported-improved | 导入后仍 partial | `from`/propositions 给出 planar magnetic radial ordering 的局部模型，note 未声称完整 Hohenberg–Kohn 理论。 |
| EA-01 | imported-improved | 导入后仍 partial | 旋转不变 cell-energy 的弹性常数对称性有上游命题，连续体能量与一般材料构型未覆盖。 |
| EA-17 | imported-improved | 导入后仍 partial | Korn 不等式仅对 compactly supported displacement 的条件版本，域边界与一般函数空间未闭合。 |
| EA-18 | imported-improved | 导入后仍 partial | Navier–Lamé stationarity 从显式各向同性能量得到，边值问题与解的存在唯一性不在 `from` scope。 |
| EA-19 | imported-improved | 导入后仍 partial | Saint-Venant 扭转的显式圆/椭圆例有 propositions，通用截面与完整边界构造缺失。 |
| EA-22 | imported-improved | 导入后仍 partial | Hertz 接触公式按给定弹性参数成立，接触问题 PDE 推导和一般几何没有覆盖。 |
| EA-28 | imported-improved | 导入后仍 partial | `FilamentFracture.Basic` 只证明指定五维 K5 矩阵的特征多项式、Jordan 链和 gain threshold，catalog note 明确不推导 fracture physics 或 crack onset。 |
| EC-08 | imported-improved | 导入后仍 partial | `Stoodfast.Chemistry.Grahame` 仅有平面对称电解质 PB first integral，曲面、非对称电解质和一般边界条件明确排除。 |
| EC-09 | imported-improved | 导入后仍 partial | MHC 仅证明大过电位饱和极限，能量依赖 DOS、多步机制和完整积分模型未证明。 |
| EC-11 | imported-improved | 导入后仍 partial | Levich Gamma 积分与闭式标度来自给定 leading-order integral，边界层方程和有限 Schmidt 修正未覆盖。 |
| EC-13 | imported-improved | 导入后仍 partial | Bjerrum 只有 cutoff threshold limit，关联常数定义、Boltzmann 推导与强关联渐近未证明。 |
| EC-14 | imported-improved | 导入后仍 partial | Maier–Kelley 热容和经验 transference 模型的闭式关系已导入，输运推导、其他热容/活度模型未覆盖。 |
| EC-15 | imported-improved | 导入后仍 partial | de Levie 仅给实部低/高频极限，复阻抗传输线推导、虚部和孔径分布未覆盖。 |
| EG-05 | imported-improved | 导入后仍 partial | `Englib.Environmental.River` 提供给定参数的 Streeter–Phelps 显式解，河流模型推导和一般源项未覆盖。 |
| EL-02 | imported-improved | 导入后仍 partial | Coulomb/Gauss 命题依赖给定点电荷与散度定理，分布源、边界条件和完整 Maxwell 构造未闭合。 |
| EL-05 | imported-improved | 导入后仍 partial | Maxwell 方程和 continuity 以显式三维场/盒电荷模型为主，规范、源存在性和一般边值问题缺失。 |
| EL-06 | imported-improved | 导入后仍 partial | 真空波方程和平面波有上游 propositions，波包、一般解和介质情形未覆盖。 |
| EL-07 | imported-improved | 导入后仍 partial | Gauge transformation/Lorenz gauge 的局部存在命题已导入，全球规范选取与拓扑障碍未覆盖。 |
| EL-08 | imported-improved | 导入后仍 partial | retarded solution 依赖给定 Green function，源的正则性、唯一性与一般时空边界未证明。 |
| EL-16 | imported-improved | 导入后仍 partial | Kirchhoff propagator/Huygens 仅是三维波方程显式版本，奇异源与其他维度不在 scope。 |
| EL-43 | imported-improved | 导入后仍 partial | PaulTrap3D 只处理指定 D4h harmonic potential 与临界点，未建立一般 RF trap 分类。 |
| EM-08 | imported-improved | 导入后仍 partial | Frozen-density embedding 的能量加和以给定 fragment density 为输入，density partition/变分一致性未覆盖。 |
| EM-10 | imported-improved | 导入后仍 partial | ONIOM energy additivity 是代数分解，层间耦合、力和优化性质未证明。 |
| ES-03 | imported-improved | 导入后仍 partial | Casida/Ring-Riccati 仅给线性响应有限矩阵关系，真实 TDDFT kernel、激发谱完备性未覆盖。 |
| ES-07 | imported-improved | 导入后仍 partial | 离散 Berry phase 的有限网格命题已导入，连续带隙、规范不变性和 Chern 拓扑未完整覆盖。 |
| FD-03 | imported-improved | 导入后仍 partial | BioCore 证明守恒/计量平衡的抽象网络命题，化学反应机理和一般元素分析不在 scope。 |
| FL-01 | imported-improved | 导入后仍 partial | Bernoulli 只沿给定 steady inviscid streamline，流场存在性、跨流线常数和粘性修正未覆盖。 |
| GR-03 | imported-improved | 导入后仍 partial | Schwarzschild geodesic 的 perihelion/light-deflection 局部公式已导入，完整 GR 推导和高阶修正缺失。 |
| GR-10 | imported-improved | 导入后仍 partial | Birkhoff 记录为局部静态球对称真空模型，全球正则性、拓扑和匹配条件未覆盖。 |
| GR-16 | proved-partial | 需新证明 | 目录只标本地 `proved-partial`，正质量定理的完整几何假设、渐近平坦构造和核心不等式仍缺主证明链，不能按 import 升级。 |
| GR-18 | imported-improved | 导入后仍 partial | Lightlike Raychaudhuri/Hawking focusing 是 analytic core，catalog note 明确不包含完整 singularity theorem 的全局几何构造。 |
| GR-32 | imported-improved | 导入后仍 partial | spherical magnetic Yang–Mills stress identities 仅为 reduced ansatz，完整 Yang–Mills 场方程和一般规范场未覆盖。 |
| IM-03 | imported-improved | 导入后仍 partial | London C6/R6 与 pairwise sum 依赖给定极化/色散系数，量子微扰推导和多体非加和效应未证明。 |
| KN-14 | imported-improved | 导入后仍 partial | Matrix-tree/tree-constant kernel basis 有上游命题，复杂平衡存在性与全网络动力学未覆盖。 |
| KN-16 | imported-improved | 导入后仍 partial | enzyme occupancy cap alternative 是特定循环模型的稳定性分支，通用酶动力学未覆盖。 |
| KN-17 | imported-improved | 导入后仍 partial | branching convergence 仅在 small-load 条件及指定网络假设下，任意分支网络和全局收敛未证明。 |
| MB-02 | imported-improved | 导入后仍 partial | Jordan–Wigner CAR/Majorana 关系已有多个上游命题，表示唯一性、无限格点和完整 Dirac raising/lowering 仍缺失。 |
| MB-04 | imported-improved | 导入后仍 partial | Wick theorem 只覆盖有限/准自由态版本，时间序列、相互作用和一般场论形式未覆盖。 |
| MB-10 | imported-improved | 导入后仍 partial | Klyachko generalized Pauli constraints 处理有限维纯费米子条件，完整 RDM representability 与混态版本未闭合。 |
| MB-18 | imported-improved | 导入后仍 partial | η-pairing ODLRO 仅证明指定态和有限模型的相关命题，热力学极限与一般 Hubbard 参数未覆盖。 |
| MD-08 | imported-improved | 导入后仍 partial | virial theorem 及 homogeneous 特例由 lean-mechanics 导入，压力统计系综和一般势能未覆盖。 |
| MD-10 | imported-statement-extended | 需新证明 | `FormalChem` 只提供 LJ8/二维 LJ5–7 的声明扩展，状态不是完整 imported proof，需先核对 statement 与来源再补证明。 |
| MF-02 | imported-improved | 导入后仍 partial | Hartree–Fock stationarity/有限 determinant manifold 命题存在，完整 SCF 存在唯一性、Aufbau 与连续极限未覆盖。 |
| MF-09 | imported-improved | 导入后仍 partial | unrestricted HF no-unfilled-shell 是特定有限模型命题，简并、约束和一般基组未覆盖。 |
| MR-13 | imported-improved | 导入后仍 partial | charge-neutrality/Fermi-level quadratic 是有限态密度和掺杂模型，能带结构、温度依赖和一般半导体模型未覆盖。 |

## 总结

本组没有“可直接导入”项。45 条已有上游证明但 catalogue 明确保留局部或条件 scope，归入“导入后仍 partial”。GR-16 与 MD-10 缺少可直接闭合父命题的证明链，归入“需新证明”。这些判断不等同于科学审核或升级批准，后续仍需 proposition 对照、statement/proof/test 构建、comparator、来源核对及人工审核。
