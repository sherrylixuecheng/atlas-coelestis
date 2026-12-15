# 待独立形式化的科学命题

以下是从来源审阅中提炼的命题，供 Atlas 独立建立定义与证明。这里不登记为已证明，
也不包含上游证明代码。科学模型与原始文献仍需复核。

## Cornell 势的径向驻点

若裸 Cornell 势取 $V(r)=-\alpha/r+\kappa r$，且 $\alpha,\kappa,r>0$，则
$V'(r)=\alpha/r^2+\kappa>0$，故正半轴无驻点。这里不含离心项或量子动能。

来源 [KernelV1.lean](https://github.com/DavidLoweOKC/Faith-Thru-Physics-Lean-4-/blob/7497b801c91cfd9729c227ee7aadb1deea0e206a/KernelV1.lean)，
`bare_cornell_has_no_positive_radius_stationary_point`。

## 周期排斥链的均匀构型

对所审阅的有限周期单元能量模型，若指数 $p>1$、密度 $\rho>0$，且
$\pi^2/(8p)\leq\rho^{p-1}$，均匀构型达到最小能量，等号成立当且仅当构型均匀。
需先独立重建单元、截断及能量定义。该结论不自动覆盖任意库仑多体系统。

来源 [CoulombChain.lean](https://github.com/fiveturnll/alternating-coulomb-results/blob/0bbe2e463ea2224e718d292dc248165c4ba110a6/inverse-square/CoulombChain.lean)，
`coulomb_crystallization`。

## 各向同性误差下的搜索成功率

在来源定义的各向同性误差分布、归一化初态、正整数步数 $G$ 与 $0<\sigma<1$ 下，
平均成功概率为 $\sigma^{2G}p_\mathrm{ideal}+(1-\sigma^{2G})/2^n$。
需明确误差分布和采样约定。现有上游证明依赖额外积分公理，独立证明须解决该积分步骤。

来源 [MainTheorem.lean](https://github.com/lazyoracle/isotropic-grover-proof/blob/v4.35.0/IsotropicGroverProof/MainTheorem.lean)，
`isotropicGrover_main`。

## 有限维量子信道的相对熵检验

来源研究平行使用信道时的 Stein 型检验。待重建的具体命题是在给定输出支撑条件下，
对块输出构造具有指定渐近速率的检验。需先明确所用散度、正则化、误差阈值与极限顺序，
并核查支撑条件如何由信道假设推出。暂不将其登记为完整 Stein 定理。

来源 [quantum-channel-stein-lean](https://github.com/liuchliuch/quantum-channel-stein-lean/tree/2c1e4d14a29bdf005a5cf7dea133dc93c8eddca3)，
`block_output_support`、`eventually_parallel_test_below_rate`。

## Landauer 功下界的条件形式

若过程满足平均功不小于总自由能变化的第二定律假设，且该变化为 $T\log 2$
（取 $k_B=1$），则平均功至少为 $T\log 2$。关键工作是针对具体过程证明第二定律假设。
现有 Atlas 的 Landauer 与非平衡自由能条目应先比较。

来源 [Delete.lean](https://github.com/miosync-masa/crud-thermodynamic/blob/dbd6e125ee642d975f55e01263a990d7f0fabcdc/lean4-proof/CRUDThermo/CRUD/Delete.lean)，
`landauer_from_crud`。

## 使用方式

每次选题先比对现有目录及 Mathlib 的定义和结论。数学陈述可独立证明，代码须自行编写，
并保留科学来源。完成目标及必要依赖的 Lean 构建、公理检查和目录检查后再登记证明。

## 扩展索引

更多逐声明线索见[科学命题候选索引](scientific-candidate-index.md)，原始声明定位见[CSV](scientific-candidate-declarations.csv)。索引含辅助引理与未审查声明，不能直接视为已验证的科学结论。

前文量子信道来源使用 Apache-2.0，Landauer 来源使用 MIT；它们是额外的科学线索，不属于无明确许可来源。
