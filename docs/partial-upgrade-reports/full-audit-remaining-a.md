# Full audit remaining A

只读审计，范围为指定的 42 个 `proved-partial` / `imported-improved` 条目。逐项检查了 catalogue 的 `from`、`draft_modules`、`crosslist`、`propositions`，以及 `docs/imports.md`、`census/` 和 `vendor/`。census 中的命中是 survey 记录，不能替代已导入的 Lean declaration。除明确列出 `from` 的条目外，没有发现可直接导入且能覆盖父理论的精确上游声明。

| ID | 分类 | 证据与结论 |
|---|---|---|
| AC-16 | 需 Sol 补证明 | 仅有 Bondi reconstruction/global-solution 本地草稿及 AC-25/27/31 crosslist。catalogue 明确缺全局物理解的存在、唯一性和远场匹配，未发现 `from` 或精确外部 declaration。 |
| AM-24 | 需 Sol 补证明 | 只有 Sisyphus reduced-model 草稿和 AM-40/44/45 crosslist。目录明确保留 time-dependent elimination、原子运动耦合、完整扩散与 Fokker–Planck 缺口。 |
| AM-28 | 需 Sol 补证明 | 有有限 hopping density 与正 stationary amplitude 的局部结果，不能覆盖 R³ GP 泛函的 continuum minimizer、唯一性和正性。无 `from`。 |
| AM-29 | 需 Sol 补证明 | FanoLineShape/ChannelElimination 只处理有效单共振及有限 continuum 模型，catalogue 明确一般驱动仍开放。无 `from`。 |
| BS-09 | 需 Sol 补证明 | 仅有有限网格、谱隙、投影和泄漏草稿，缺一般慢变 envelope 方程及误差闭合。无 `from`。 |
| BS-10 | 需 Sol 补证明 | 仅有 rank-one/two-band gauge、Fourier 和 localization 结果，catalogue 明确一般连续孤立带结果开放。无 `from`。 |
| BS-16 | 需 Sol 补证明 | 只覆盖二维/三维特定 composite-band/Chern obstruction 草稿，未覆盖更高维或对称保持 Wannier 基。无 `from`。 |
| BS-20 | 需 Sol 补证明 | 已有 `Coelestis.SolidElectronic.nm_stress_theorem`, `nm_stress_tensor_component`, `nm_dilation_pressure`, `periodic_ring_strain_stress`，但都是有限维/离散模型。continuum many-electron、Ewald、热力学极限和 Pulay stress 仍缺。 |
| CD-04 | 需 Sol 补证明 | CD-57/87/90 给出一、有限多 magnon sector 的坐标 Bethe 方程，非零性、解的存在和 completeness 仍缺。无 `from`。 |
| CD-07 | 需 Sol 补证明 | 只有单边界 impurity 等确定性结果，随机 Anderson operator 与 almost-sure localization 未形式化。无 `from`。 |
| CD-09 | 需 Sol 补证明 | 有有限 spin-1/2 ring twist/energy infimum 结果，完整 half-odd-integer-spin theorem 仍开放。无 `from`。 |
| CD-11 | 需 Sol 补证明 | 有 sign-definite graph/Tasaki 条件下的局部结论，CAR projection、一般 lattice connectivity 与 total-spin 识别仍缺。无 `from`。 |
| CD-14 | 需 Sol 补证明 | 仅有 Haldane 两带 closing locus 与局部 gauge 草稿，occupied-band Chern number 和 net-flux interpretation 明确未证明。无 `from`。 |
| CD-20 | 需 Sol 补证明 | CD-48/58 形成 planar GL surface-energy sign 的局部装配，非临界 regime 的 attainment 仍开放。无 `from`。 |
| CD-22 | 需 Sol 补证明 | 只有不等三聚体、Marshall/reference overlap 与 sector ordering 局部结果，完整 Lieb–Mattis ground-spin theorem 未闭合。无 `from`。 |
| CE-10 | 需 Sol 补证明 | Graetz radial modes、Green inverse、orthogonality 和 bounds 已有草稿，但 circular-tube eigenfunction solution 与 Nusselt limit 明确仍开放。无 `from`。 |
| CM-14 | 需 Sol 补证明 | catalogue 仅提供本地 draft/crosslist 范围，未给 `from` 或精确外部 Lean declaration，不能直接 import。 |
| CM-25 | 需 Sol 补证明 | catalogue 仅提供本地 draft/crosslist 范围，未给 `from` 或精确外部 Lean declaration，不能直接 import。 |
| CP-03 | 需 Sol 补证明 | 仅有局部 critical-phenomena 草稿，未发现 `from`。现有 census 命中不包含可复用 declaration。 |
| CP-05 | 需 Sol 补证明 | census 仅为 materials/physics survey 记录，catalogue 没有 `from`。需按本地 proposition 继续证明。 |
| CP-06 | 需 Sol 补证明 | 无 `from` 或 admitted vendor source，不能直接 import。 |
| CP-11 | 需 Sol 补证明 | 无 `from` 或精确上游 Lean declaration，保留 partial。 |
| CP-18 | 需 Sol 补证明 | census 只有 survey 命中，未提供 formal source。无 `from`。 |
| CP-19 | 需 Sol 补证明 | 无 `from` 或 vendor declaration，不能按 import 升级。 |
| CP-22 | 需 Sol 补证明 | 无 `from` 或精确 external theorem，保留为本地证明工作。 |
| EA-14 | 需 Sol 补证明 | 无 `from`，现有 entry 只列本地 draft/crosslist，未发现 exact imported parent。 |
| EL-10 | 需 Sol 补证明 | 无 `from` 或 vendor theorem，不能直接导入。 |
| EL-45 | 需 Sol 补证明 | 目录中的 radiation/field 结果是局部模型，未给 external source declaration。 |
| EL-46 | 需 Sol 补证明 | 仅有 reciprocity/radiating-box 草稿，catalogue 明确 Silver–Mueller 极限链仍需完成。无 `from`。 |
| FL-06 | 需 Sol 补证明 | FL-36/43 给 reduced radial stream-function 与 wall conditions，Cartesian Stokes field、traction integral 和完整 assembly 仍需证明。无 `from`。 |
| FL-07 | 需 Sol 补证明 | FL-37/42/48 只覆盖 vortex transport 或 flux-time conservation，tube strength 的空间恒定仍开放。无 `from`。 |
| FL-20 | 需 Sol 补证明 | FL-40/49 证明线性 free-free onset criterion，但 initial-value problem 未形式化。无 `from`。 |
| GR-14 | 需 Sol 补证明 | GR-45/52/53/56/60 是 Hawking–Penrose 的条件性局部组件，trapped set、causal-line extraction、curvature focusing 的一般链仍缺。无 `from`。 |
| GR-15 | 需 Sol 补证明 | 有 Lovelock finite-coordinate cutoff 和 affine/linearized coefficient declarations，但 continuum natural symmetric divergence-free tensor classification 未覆盖。`docs/imports.md` 只描述未选 converse，未提供可直接导入的完整父命题。 |
| GR-27 | 需 Sol 补证明 | GR-48 只比较同一 regular generator family 的 cuts，global event-horizon area argument 与 general cuts 仍开放。无 `from`。 |
| MK-12 | 需 Sol 补证明 | MK-23/27/36 给 quasistatic radial field、mode threshold 和 harmonic traces，free-boundary mode law/completeness/nonlinear stability 未覆盖。无 `from`。 |
| MK-14 | 需 Sol 补证明 | MK-24/28/34/35 是 supplied jets、barriers 与 interval comparison 的局部结果，general-dimensional comparison、interface generation 和 convergence theorem 未证明。无 `from`。 |
| MK-15 | 需 Sol 补证明 | 只有 one-dimensional periodic quartic coarsening drafts，catalogue 指向一般维度 Kohn–Otto theorem 但未给 imported declaration。无 `from`。 |
| MR-40 | 导入后仍 partial | `from=[openmaterials-ai:OMAIElectronicStatistics#boltzmannMobility_le_matthiessen]`，精确 declaration `OMAI.PhyslibBridge.ElectronicStatistics.boltzmannMobility_le_matthiessen` 已记录。只覆盖有限态/松弛时间模型，推导、偏差和温度依赖仍不在 scope。 |
| NE-05 | 导入后仍 partial | `from=[Mathlib:Mathlib.Probability.BrownianMotion.Basic]`，精确 declarations 为 `IsPreBrownianReal.hasLaw_sub`, `hasIndepIncrements`, `IsBrownianReal.smul`, `IsPreBrownianReal.inv`。Mathlib 模块未提供 existence theorem，故仍 partial。 |
| NE-06 | 导入后仍 partial | `from=[stoodfast-lean:Stoodfast.Fields.Electromagnetism.Emission]`，精确 declarations 为 `johnson_derived`, `johnson_classical`。Nyquist transmission-line derivation、general impedance/losses 和 detector response 未覆盖。 |
| NE-11 | 导入后仍 partial | `from=[openmaterials-ai:OMAIMDCorrelations#catalogMSD_eq_vacf]`，精确 declaration `OMAI.PhyslibBridge.MDCorrelations.catalogMSD_eq_vacf` 已记录。只覆盖 sampled periodic-record identity，diffusivity/long-time limit 属于 Atlas extension，统计收敛仍缺。 |

## 汇总

- 可直接 import：0。
- 导入后仍 partial：MR-40、NE-05、NE-06、NE-11，共 4 条。
- 需 Sol 补证明：其余 36 条。这里的分类表示没有可替代父理论的精确上游 declaration，不表示所有本地 draft 都尚未有机器证明。
- 信息不足：0。CM/CP/EA/EL 中若干条的 catalogue 描述较短，但已足以确认没有 `from` 或可核验的 exact source，不能据此虚构 import。
