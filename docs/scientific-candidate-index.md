# 科学命题候选索引

以下按声明定位，供独立筛选和重证。每条均为候选，尚未核验完整依赖、公理、物理假设或与 Atlas 的等价性。无明确代码授权的来源仅链接，不复制证明。

## 已阅读线索

- **bare_cornell_has_no_positive_radius_stationary_point** — 正参数的裸 Cornell 势在正半径无驻点；不含动能或离心项。 [源码定位](https://github.com/DavidLoweOKC/Faith-Thru-Physics-Lean-4-/blob/7497b801c91cfd9729c227ee7aadb1deea0e206a/KernelV1.lean#L113)
- **coulomb_crystallization** — 有限周期逆平方单元模型在给定密度阈值下的均匀构型能量极小性；需核对等号条件与截断定义。 [源码定位](https://github.com/fiveturnll/alternating-coulomb-results/blob/0bbe2e463ea2224e718d292dc248165c4ba110a6/inverse-square/CoulombChain.lean#L13)
- **positions_crystallization** — 从位置变量表达周期链均匀构型的结晶结论；与单元变量版本区分。 [源码定位](https://github.com/fiveturnll/alternating-coulomb-results/blob/0bbe2e463ea2224e718d292dc248165c4ba110a6/inverse-square/CoulombChain.lean#L27)
- **isotropicGrover_main** — 各向同性误差下的 Grover 平均成功率；上游依赖额外积分公理。 [源码定位](https://github.com/lazyoracle/isotropic-grover-proof/blob/522a2a7f7a4164989e850b7ae0ebb183354273b9/IsotropicGroverProof/MainTheorem.lean#L63)
- **besseli_upper_bound** — 修正 Bessel 函数的上界，作为格点规范模型的辅助结果。 [源码定位](https://github.com/navindutta/yang-mills-lean4/blob/c766fca2a81882517511d70fcad9ea5aba8c2e37/PolymerExpansion/BesselBounds.lean#L80)
- **gaugePolymerWeight_satisfiesKP** — 格点规范聚合物权重满足来源给定的 Kotecký–Preiss 条件；阈值参数定义需复核。 [源码定位](https://github.com/navindutta/yang-mills-lean4/blob/c766fca2a81882517511d70fcad9ea5aba8c2e37/PolymerExpansion/LatticeGaugePolymer.lean#L227)
- **shell_minimum** — 特定参数约束下离散 Hartree–Fock 模型的壳层构型达到全局极小值。 [源码定位](https://github.com/CXY-one/hf-kinetic/blob/04e0fd3d89e0be02585b34ba4c23545cc89ada6c/lean/HFKinetic/Global.lean#L59)
- **shell_unique** — 同一离散模型的极小解唯一性条件；需核查等价变换。 [源码定位](https://github.com/CXY-one/hf-kinetic/blob/04e0fd3d89e0be02585b34ba4c23545cc89ada6c/lean/HFKinetic/Global.lean#L78)
- **concentration_dimer** — 特定双格点模型存在占据数不同的精确与 HF 基态见证。 [源码定位](https://github.com/CXY-one/hf-kinetic/blob/04e0fd3d89e0be02585b34ba4c23545cc89ada6c/lean/HFKinetic/Witness.lean#L93)
- **kinetic_transfer** — 把动能差界转成总动能差界的代数步骤；本身不是物理反例的完整证明。 [源码定位](https://github.com/CXY-one/hf-kinetic/blob/04e0fd3d89e0be02585b34ba4c23545cc89ada6c/lean/HFKinetic/Transfer.lean#L71)
- **arbitrary_drop** — 三中心模型在指定开放集条件下的下降构造。 [源码定位](https://github.com/CXY-one/hf-kinetic/blob/04e0fd3d89e0be02585b34ba4c23545cc89ada6c/three/Triad/Drop.lean#L114)
- **antiferro_ising_triangle_frustration_floor** — 三角反铁磁 Ising 自旋能量在指定归一化下的上下界。 [源码定位](https://github.com/xaviercallens/SocrateAI-Scientific-QuantumComputing/blob/153edfedd6e0a9653157271da4c47089ab09d8fb/lean/CatCircuits/A2TriangleBracket.lean#L24)
- **antiferro_ising_triangle_floor_attained** — 三角反铁磁 Ising 能量下界可达到。 [源码定位](https://github.com/xaviercallens/SocrateAI-Scientific-QuantumComputing/blob/153edfedd6e0a9653157271da4c47089ab09d8fb/lean/CatCircuits/A2TriangleBracket.lean#L30)
- **a2_two_sided_energy_bracket** — 给定有效项及预设变分上界时的双侧能量界。 [源码定位](https://github.com/xaviercallens/SocrateAI-Scientific-QuantumComputing/blob/153edfedd6e0a9653157271da4c47089ab09d8fb/lean/CatCircuits/A2TriangleBracket.lean#L91)
- **dark_state_zero_escape_rate** — 所定义跳跃算符对零振幅输入的逃逸率为零；须检查暗态定义是否具物理内容。 [源码定位](https://github.com/xaviercallens/SocrateAI-Scientific-QuantumComputing/blob/153edfedd6e0a9653157271da4c47089ab09d8fb/lean/CatCircuits/A2TriangleBracket.lean#L118)
- **wrong_jump_operator_positive_leakage** — 非零整数振幅在所选错误跳跃算符下有正泄漏。 [源码定位](https://github.com/xaviercallens/SocrateAI-Scientific-QuantumComputing/blob/153edfedd6e0a9653157271da4c47089ab09d8fb/lean/CatCircuits/A2TriangleBracket.lean#L137)
- **h8_min_distance_4** — 所定义扩展 Hamming 编码的非零码字重量至少为四。 [源码定位](https://github.com/xaviercallens/SocrateAI-Scientific-QuantumComputing/blob/153edfedd6e0a9653157271da4c47089ab09d8fb/lean/CatCircuits/QuantumFrustration_Piste3_E8_QEC.lean#L116)
- **steane_css_commutation** — Steane 校验矩阵的指定行在模二内积下正交。 [源码定位](https://github.com/xaviercallens/SocrateAI-Scientific-QuantumComputing/blob/153edfedd6e0a9653157271da4c47089ab09d8fb/lean/CatCircuits/QuantumFrustration_Piste3_E8_QEC.lean#L160)
- **hamiltonian_spin_flip_symmetry** — 有限 Ising 模型零场下整体翻转不改变能量。 [源码定位](https://github.com/PavelShestun/LeSca/blob/593dfcced63065bdc54598d9b5e76525f402bc85/Ising.lean#L94)
- **gibbsWeight_normalized** — 非空有限构型空间的 Gibbs 权重归一化。 [源码定位](https://github.com/PavelShestun/LeSca/blob/593dfcced63065bdc54598d9b5e76525f402bc85/Ising.lean#L142)
- **rushbrooke_scaling** — 给定 RG 指数参数化后得到 Rushbrooke 标度恒等式；未从微观模型推出。 [源码定位](https://github.com/PavelShestun/LeSca/blob/593dfcced63065bdc54598d9b5e76525f402bc85/CriticalScaling.lean#L49)
- **fisher_scaling** — 给定指数参数化下的 Fisher 标度恒等式。 [源码定位](https://github.com/PavelShestun/LeSca/blob/593dfcced63065bdc54598d9b5e76525f402bc85/CriticalScaling.lean#L60)
- **josephson_hyperscaling** — 给定指数参数化下的 Josephson 超标度关系。 [源码定位](https://github.com/PavelShestun/LeSca/blob/593dfcced63065bdc54598d9b5e76525f402bc85/CriticalScaling.lean#L71)
- **widom_scaling** — 分母非零等条件下的 Widom 标度关系。 [源码定位](https://github.com/PavelShestun/LeSca/blob/593dfcced63065bdc54598d9b5e76525f402bc85/CriticalScaling.lean#L82)
- **flory_scaling_exponent_balance** — Flory 平衡方程与指数表达式等价；不证明该近似适用于真实聚合物。 [源码定位](https://github.com/PavelShestun/LeSca/blob/593dfcced63065bdc54598d9b5e76525f402bc85/PolymerScaling.lean#L121)
- **kelvin_implies_clausius** — 存在可行热机的前提下，Kelvin 表述推出 Clausius 表述；检查自定义第二定律公理。 [源码定位](https://github.com/Youjack/thermodynamics.lean/blob/b6bd8449b8e6de495b43a9e2bbe4612dc6f4ce3e/Thermodynamics/SecondLaw.lean#L149)
- **clausius_implies_kelvin** — 存在可行热泵的前提下，Clausius 表述推出 Kelvin 表述；检查自定义公理。 [源码定位](https://github.com/Youjack/thermodynamics.lean/blob/b6bd8449b8e6de495b43a9e2bbe4612dc6f4ce3e/Thermodynamics/SecondLaw.lean#L192)
- **carnot_thm** — 可行热机效率不超过可逆热机效率，限来源定义与假设。 [源码定位](https://github.com/Youjack/thermodynamics.lean/blob/b6bd8449b8e6de495b43a9e2bbe4612dc6f4ce3e/Thermodynamics/SecondLaw.lean#L309)
- **rvsblEff_universal** — 可逆效率的普适性，来源另设可逆过程存在性公理。 [源码定位](https://github.com/Youjack/thermodynamics.lean/blob/b6bd8449b8e6de495b43a9e2bbe4612dc6f4ce3e/Thermodynamics/Temperature.lean#L46)
- **eq_8_4_4_clapeyron** — 在 ClapeyronAt 假设下给出共存线斜率 ΔS/ΔV；检查假设是否已包含结论。 [源码定位](https://github.com/w-o-lambert/thermodynamics-alpha/blob/f6c7978781461db64c9a752b4a9e323b9db9dbe7/ClassicalThermodynamics/Applications/DeVoe2020/ClassicalRelations.lean#L20)
- **eq_8_4_5_enthalpy_clapeyron** — Clapeyron 关系的焓形式；检查所需平衡条件。 [源码定位](https://github.com/w-o-lambert/thermodynamics-alpha/blob/f6c7978781461db64c9a752b4a9e323b9db9dbe7/ClassicalThermodynamics/Applications/DeVoe2020/ClassicalRelations.lean#L32)
- **eq_7_5_10_joule_thomson** — Joule–Thomson 系数的定义式；非零热容等物理条件需另审。 [源码定位](https://github.com/w-o-lambert/thermodynamics-alpha/blob/f6c7978781461db64c9a752b4a9e323b9db9dbe7/ClassicalThermodynamics/Applications/DeVoe2020/ClassicalRelations.lean#L40)
- **eq_11_3_9_kirchhoff_differential** — Kirchhoff 反应焓温度导数关系，依赖 KirchhoffAt。 [源码定位](https://github.com/w-o-lambert/thermodynamics-alpha/blob/f6c7978781461db64c9a752b4a9e323b9db9dbe7/ClassicalThermodynamics/Applications/DeVoe2020/ClassicalRelations.lean#L48)
- **eq_12_1_4_gibbs_helmholtz** — Gibbs–Helmholtz 导数关系，依赖 GibbsHelmholtzAt。 [源码定位](https://github.com/w-o-lambert/thermodynamics-alpha/blob/f6c7978781461db64c9a752b4a9e323b9db9dbe7/ClassicalThermodynamics/Applications/DeVoe2020/ClassicalRelations.lean#L55)
- **eq_12_1_13_van_t_hoff** — van ’t Hoff 关系的对数导数形式，依赖 VanTHoffAt。 [源码定位](https://github.com/w-o-lambert/thermodynamics-alpha/blob/f6c7978781461db64c9a752b4a9e323b9db9dbe7/ClassicalThermodynamics/Applications/DeVoe2020/ClassicalRelations.lean#L62)
- **section5_5_gibbsDuhem_constantTP** — 恒温恒压 Gibbs–Duhem 关系，依赖 GibbsDuhem 假设。 [源码定位](https://github.com/w-o-lambert/thermodynamics-alpha/blob/f6c7978781461db64c9a752b4a9e323b9db9dbe7/ClassicalThermodynamics/Applications/DeVoe2020/Extensivity.lean#L57)
- **ideal_entropyOfMixing_nonneg** — 理想混合熵非负，要求 R 非负、各组分分数在零与一之间。 [源码定位](https://github.com/w-o-lambert/thermodynamics-alpha/blob/f6c7978781461db64c9a752b4a9e323b9db9dbe7/ClassicalThermodynamics/Applications/KirkwoodOppenheim1961/IdealSolutions.lean#L37)
- **criticalCompressibilityFactor_eq_three_eighths** — 范德瓦耳斯模型临界压缩因子为 3/8，要求排除体积、气体常数及临界温度非零。 [源码定位](https://github.com/w-o-lambert/thermodynamics-alpha/blob/f6c7978781461db64c9a752b4a9e323b9db9dbe7/ClassicalThermodynamics/Models/Berthelot/Pure/CriticalCoordinates.lean#L25)
- **poincare_3d_cube_from_dirichlet_face** — 立方体上一侧面零边界的 Poincaré 型估计；需核对切片正则性假设。 [源码定位](https://github.com/vladimirberestnev0-droid/NavierStokesMathlib/blob/047d5a4faa350401d075ca6df658bdb66a150bc6/NavierStokesMathlib/Layer1_Foundations/Poincare3DCubeBridge.lean#L111)
- **derive_energy_balance_from_pde** — 由指定涡量 PDE 及积分可微性等条件导出能量平衡。 [源码定位](https://github.com/vladimirberestnev0-droid/NavierStokesMathlib/blob/047d5a4faa350401d075ca6df658bdb66a150bc6/NavierStokesMathlib/Layer3_ConformalRegularity/Koshi.lean#L90)
- **coupled_enstrophy_deriv_nonpos** — 耦合模型涡量平方积分导数非正，依赖来源的耗散假设。 [源码定位](https://github.com/vladimirberestnev0-droid/NavierStokesMathlib/blob/047d5a4faa350401d075ca6df658bdb66a150bc6/NavierStokesMathlib/Layer3_ConformalRegularity/ContDiff.lean#L105)
- **hasDerivAt_pairAttraction** — 替代 DST 模型中成对吸引函数的导数，要求分母非零；不视为标准电磁定律。 [源码定位](https://github.com/hypernumbernet/double-spacetime-lean/blob/e733e090c4345430f68ff4ea45815de99e26f402/DstDiophantine/Gravity/ElectronForce.lean#L64)
- **pairAttraction_strictMono_outer** — 替代模型外区间成对吸引函数的严格单调性；不代表模型已获物理验证。 [源码定位](https://github.com/hypernumbernet/double-spacetime-lean/blob/e733e090c4345430f68ff4ea45815de99e26f402/DstDiophantine/Gravity/ElectronForce.lean#L558)


## 补充命题线索

- **sis_threshold_exact** — 有限 SIS 模型的阈值表达式；需核对边权与感染、恢复率定义。 [源码定位](https://github.com/Logic1311/balanced-crn-molecularity/blob/7ad3248dc5036b674a61e79c9da5fd0cb75c72e0/lean/EpidemicApplications.lean#L602)
- **massAction_boundary_no_go** — 质量作用模型在来源给定条件下的边界排除结论。 [源码定位](https://github.com/Logic1311/balanced-crn-molecularity/blob/7ad3248dc5036b674a61e79c9da5fd0cb75c72e0/lean/EpidemicApplications.lean#L419)
- **massAction_global_no_go** — 质量作用模型的全局排除结论；依赖指定网络与条件。 [源码定位](https://github.com/Logic1311/balanced-crn-molecularity/blob/7ad3248dc5036b674a61e79c9da5fd0cb75c72e0/lean/EpidemicApplications.lean#L452)
- **levyLieb_convex** — Levy–Lieb 泛函凸性，需核查态空间与可容许密度。 [源码定位](https://github.com/xyzw/tsga_sdft/blob/cf392ad5009127973069bd63a5f730745f4780d5/lean/TSGA/StateMixing.lean#L90)
- **levyLieb_spin_removal** — 自旋消去与约束搜索的关系，依赖来源中的态定义。 [源码定位](https://github.com/xyzw/tsga_sdft/blob/cf392ad5009127973069bd63a5f730745f4780d5/lean/TSGA/SpinRemoval.lean#L53)
- **coulomb_coordinate_dilation** — 库仑项在坐标伸缩下的变换关系。 [源码定位](https://github.com/xyzw/tsga_sdft/blob/cf392ad5009127973069bd63a5f730745f4780d5/lean/TSGA/CoordinateDilation.lean#L285)
- **CoulombModelInputs.lsda** — 条件式局域自旋密度近似结论，模型输入不能视为已证明。 [源码定位](https://github.com/xyzw/tsga_sdft/blob/cf392ad5009127973069bd63a5f730745f4780d5/lean/TSGA/CoulombCorollaries.lean#L16)
- **CoulombGasInputs.population_curve** — 给定气体模型输入下的自旋布居曲线。 [源码定位](https://github.com/xyzw/tsga_sdft/blob/cf392ad5009127973069bd63a5f730745f4780d5/lean/TSGA/ConditionalUEG.lean#L299)
- **ghzMeasurement_positive** — 所定义 GHZ 测量效应的正性。 [源码定位](https://github.com/d3lefts/d3lefts/blob/848317a978a3a07b4f4366661b7f644df391e4b8/research/nightfall/formalization/quantum/GHZTwoRayMeasurement.lean#L51)
- **ghzMeasurement_complete** — 所定义 GHZ 测量效应的完备性。 [源码定位](https://github.com/d3lefts/d3lefts/blob/848317a978a3a07b4f4366661b7f644df391e4b8/research/nightfall/formalization/quantum/GHZTwoRayMeasurement.lean#L57)
- **ghz_measurement_attains_bayes_optimum** — 给定二态估计模型的测量达到 Bayes 目标值。 [源码定位](https://github.com/d3lefts/d3lefts/blob/848317a978a3a07b4f4366661b7f644df391e4b8/research/nightfall/formalization/quantum/GHZTwoRayMeasurement.lean#L71)
- **ghz_measurement_optimal_among_all_physical_povms** — 在来源的正性及分母下界假设下比较物理 POVM；检查比较范围。 [源码定位](https://github.com/d3lefts/d3lefts/blob/848317a978a3a07b4f4366661b7f644df391e4b8/research/nightfall/formalization/quantum/GHZTwoRayMeasurement.lean#L86)

## 全量声明线索

[声明索引 CSV](scientific-candidate-declarations.csv) 包含 17 个已保存审阅快照中 12,557 个 theorem/lemma 名称、路径和固定提交。它是发现线索，含辅助引理、重复结果、模型代数与未核实内容，不能当作 12,557 条科学定理。扫描排除了 vendor、测试与构建目录；CXY 仓库的第三方代码另有许可。

索引覆盖这些本地审阅快照，未覆盖全网或所有未知许可证仓库。许可证元数据为空不等于没有授权，须逐文件核查；已有明确其他许可的来源应走单独的许可审查。仅有摘要而未拿到源码的仓库仍需逐项定位。

## 目录审阅中发现、尚未逐声明定位的线索

以下来自已有筛查记录，链接固定到筛查版本。它们仍是仓库级线索，尚未确认具体声明、证明或许可范围。

- [peterdeceuster5-afk/PhotonSoul](https://github.com/peterdeceuster5-afk/PhotonSoul/tree/db566170a90b83964b9b0e22fc74c99dad16bace) — 变分 Maxwell 型结果；尚未核验具体泛函与边界条件。
- [EskimoAI/warpfactory-energy-cone-certificates](https://github.com/EskimoAI/warpfactory-energy-cone-certificates/tree/0ef4b5fc419963099dc43b233120ecdab920a4ff) — 有限应力张量的能量条件、未来锥凸性及离轴零向量反例；需核对正交标架约定。
- [Qamarbajwa/yang-mills-lean4](https://github.com/Qamarbajwa/yang-mills-lean4/tree/b89777664bbed840bce8aba9dca7451272ec6665) — 自对偶作用量下界证书中的平方完成恒等式；未建立真实曲率与拓扑荷联系。Apache 头声明需核实完整许可。
- [buare/CubeToSU3Lean_QCDDynamics](https://github.com/buare/CubeToSU3Lean_QCDDynamics/tree/9c364e396c06ab82ecb9f240074af0ce0e5d9f03) — 立方图 SU(3) 面积回路的规范抵消；先与 Atlas QF-41.1 比较，物理账本另有公理。
- [T1mberland/yuruphys](https://github.com/T1mberland/yuruphys/tree/4e3e1bfe00f19d803c5a9e1b47705c11fa1d78a15c68375873556da3d062f318) — Compton 两通道振幅抵消，依赖动量差、壳上消去与传播子逆条件。
- [jprmemgpt/YangMills](https://github.com/jprmemgpt/YangMills/tree/f7765c4d73baf36357d246662e2a93e1238d6e68) — 谱隙推导框架显式假设连接关联函数指数聚类等输入，不能当作质量隙问题已解决。
- [qiangwu2/approximate-counting-spin-glasses](https://github.com/qiangwu2/approximate-counting-spin-glasses/tree/247caaefc3fdc49f6f84e9825014688650092fee) — 自旋玻璃近似计数的物理端点；需定位具体模型、概率与误差界。
- [Vilin97/breden-swift-hohenberg-lean](https://github.com/Vilin97/breden-swift-hohenberg-lean/tree/b14e1494288b00b2cd4d9f0fd6a9db61bd44b650) — 驻态 PDE 结果；需核对方程、边界及解的存在假设。
- [vladdiethecoder/photon-fdtd](https://github.com/vladdiethecoder/photon-fdtd/tree/867343c38e95654f5f9d123ad6d3cb9ea07bd192) — Yee 离散电磁能量目标；需核对边界条件和离散更新。
- [cmu-21-321/project-boltzmann-distribution](https://github.com/cmu-21-321/project-boltzmann-distribution/tree/4a5b39a2a45bf5165b7d5c80e58de25bcf0a1713) — 有限 Gibbs 分布结果，与 SM-02 对照后再决定是否新增。
- [CAIMEOX/QuantumCapacity](https://github.com/CAIMEOX/QuantumCapacity/tree/6849aa7c3378e9b9aaa6cb08f4f8c394b9be3e34) — 量子信道容量候选，尚未定位和验证具体声明。
- [Quantum4242/anisotropic-flatband-cls](https://github.com/Quantum4242/anisotropic-flatband-cls/tree/615f089bfe1edee5b91b226dd2db2d27ecd86baf) — 35 站点支撑上的本征态条件；必须另核对支撑外方程。
- [Quantum4242/arctan-flatband-criticality](https://github.com/Quantum4242/arctan-flatband-criticality/tree/8057d4dbc4535c411e52a9aaae0e8c6b6b6303d1) — 各向异性 arctan 纤维的 ℓ² 阈值，需和同作者平带模型核对。
- [chlorogenic/kinetic-control-bounds](https://github.com/chlorogenic/kinetic-control-bounds/tree/8397f31d9cb12f7fa79c4979da2a4379f7e5b864) — 动力学控制界候选；需定位实际物理结论并核对假设。

## 下一步

优先筛掉辅助引理，核查声明是否真正表达科学结论、是否依赖额外公理或假设，再与 Atlas 现有目录逐项比较。只复用科学命题时，独立编写定义与证明，保留来源链接。无权复制的证明代码不入库。

## 索引状态

已索引仓库及各自的声明数量记录在 [索引状态表](../census/survey/scientific-candidate-index-status.csv)。状态仅表示已有声明线索，并不表示该仓库全部科学命题已筛选，或证明已进入 Atlas。筛查表的原有处置状态继续保留。

待核查仓库的当前快照见 [科学候选审阅队列](../census/survey/scientific-candidate-review-queue.csv)。该表保留筛查记录中的已有排除及暂缓决定，列出许可元数据不明确的来源。目录中的空值或 NOASSERTION 只是进一步检查的线索，不能直接判定实际授权。队列的已入库索引状态只计入声明索引，不代表已逐条筛完。

## 学科筛查报告

- [化学与相关材料候选](candidate-audit-chem.md)
- [物理候选](candidate-audit-physics.md)
- [材料科学候选](candidate-audit-materials.md)

各报告使用各自生成时的筛查快照，范围与数字可能重叠或随并行审查变化。仓库级线索尚需逐声明核对。

## 准备独立形式化的理论

- [化学理论准备表](candidate-theories-chem.md)
- [物理理论准备表](candidate-theories-physics.md)
- [材料科学理论准备表](candidate-theories-materials.md)

这些是研究和形式化任务草案。每项的后续工作由 Atlas 独立完成，来源链接说明启发和归属。交替库仑链、Hubbard 二聚体、条件自旋 DFT 及平带等候选在多个学科表中出现，属于交叉索引，正式编目时须合并核对，不应重复分配编号。部分候选的科学命题仍须根据模型定义和文献精确化，尚不能保证其拟议的一般形式成立。
