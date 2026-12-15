# 化学候选理论准备表

这份文件把候选索引中的科学线索改写成 Atlas 可以独立重建的理论任务。每一项都只是准备入库的理论，尚未进入 `catalog/`，也没有把来源仓库的代码或证明搬进来。`inspired by` 链接指向审阅时固定的公开版本，用来说明线索来源和命题背景。后续应在 Atlas 中重新定义对象、写出声明与测试，再由 Lean 检查独立实现。

## 建议优先处理的理论

### 1. 周期交替库仑链的均匀构型

在有限周期单元的逆平方相互作用模型中，取指数 `p > 1`、正密度和来源给定的密度阈值。准备形式化的结论是，均匀构型达到单元能量下界，并在附加条件下刻画等号情形。模型必须明确周期边界、截断、位置变量和能量归一化，不能把这个有限单元结果写成任意库仑多体晶化定理。

与 Atlas 的关系是材料和多体方向的候选基础结果，需先和已有晶格能量、库仑稳定性和 Lieb 型结果去重。

灵感来源：[fiveturnll/alternating-coulomb-results](https://github.com/fiveturnll/alternating-coulomb-results/tree/0bbe2e463ea2224e718d292dc248165c4ba110a6)，声明线索为 `coulomb_crystallization` 和 `positions_crystallization`。

后续工作是重建最小的有限周期模型，给出非空均匀构型见证，证明下界和等号条件，并记录模型与连续体系的差别。

### 2. 裸 Cornell 势的正半轴驻点排除

对 `V(r) = -α/r + κr`，在 `α > 0`、`κ > 0` 和 `r > 0` 下，准备形式化 `V'(r) ≠ 0`。这只是一个势函数的微积分命题，不包含径向动能、离心项、边界条件或薛定谔谱，因此不能命名为 Cornell 量子体系的完整基态结论。

它可以作为量子化学和物理中“模型到底包含哪些项”的小型测试理论，也可用于检查目录中的条件说明是否准确。

灵感来源：[Faith-Thru-Physics-Lean-4-](https://github.com/DavidLoweOKC/Faith-Thru-Physics-Lean-4-/tree/7497b801c91cfd9729c227ee7aadb1deea0e206a)，声明线索为 `bare_cornell_has_no_positive_radius_stationary_point`。

后续工作是独立写出参数域和导数命题，并加入含离心项时的对照命题，避免把两个模型混用。

### 3. 有限模型中的 Hartree–Fock 壳层与动能候选

候选模型包含有限参数的 Hartree–Fock 能量、壳层候选构型、极小值或唯一性条件，以及由动能差和相互作用差组成的转移界。准备入库时应把具体参数、轨道空间、交换项、占据数和归一化都写成显式假设。一个数值见证不能替代一般定理。

该方向与 Atlas 的 `MF-02`、`MF-08` 有潜在关系，需将新命题拆成有限模型的独立子命题，逐条和现有 Hartree–Fock 变分结果比较。

灵感来源：[CXY-one/hf-kinetic](https://github.com/CXY-one/hf-kinetic/tree/04e0fd3d89e0be02585b34ba4c23545cc89ada6c) 以及 [hartree-fock-kinetic-witness](https://github.com/hyperammonemia/hartree-fock-kinetic-witness)。前者的原始部分和后者的完整授权范围仍需单独核查，因此这里只记录科学线索。

后续工作是先选一个最小二聚体或有限轨道模型，写非空测试和已知能量检查，再决定哪些结果能成为新的 `MF` 命题。

### 4. 条件自旋密度泛函估计

候选理论包括 Levy–Lieb 泛函的凸性、自旋移除与约束搜索的关系、库仑项在坐标伸缩下的变换，以及在局域化、可表示性和试探族假设下的局域自旋密度近似估计。每项必须保留其输入条件，不能把“给定模型输入后的推论”扩大成一般 DFT 定理。

这组任务应先与现有 `DF-04` 的 Levy–Lieb 结果和 `DF-05` 的有限模型结果逐命题去重，再确定新命题是推广、特例还是桥接引理。

灵感来源：[xyzw/tsga_sdft](https://github.com/xyzw/tsga_sdft/tree/cf392ad5009127973069bd63a5f730745f4780d5)。

后续工作是独立定义有限维自旋密度和约束搜索，先证明凸性、伸缩等不依赖具体近似泛函的部分，再单列近似输入。

### 5. 反应网络的弱可逆漂移界

对有限化学反应网络，准备形式化弱可逆条件下的标量漂移界、边界排除和正正交区域的不变性。反应速率、化学计量矩阵、正性和守恒量必须明确，不能只凭网络名称推断动力学性质。

灵感来源：[Logic1311/balanced-crn-molecularity](https://github.com/Logic1311/balanced-crn-molecularity/tree/7ad3248dc5036b674a61e79c9da5fd0cb75c72e0)。

后续工作是选一个最小弱可逆网络，证明标量函数的导数界和边界结论，并与 Atlas 已有 `KN-06`、`KN-23` 的守恒和收敛结果逐条比较。

### 6. 非质量作用动力学的多稳态候选

候选包括四状态网络的线性稳定性证书、Arrhenius 方程的根计数，以及 Hill 反馈模型的多稳态条件。这些是不同方程和不同参数域的理论，不能合并成一个“反应网络多稳态定理”。

灵感来源：[crnt-multistationarity](https://github.com/ivan-fr/crnt-multistationarity/tree/3d3c11a5d1698364c63b1f29286b6b39ac516c) 和 [crnt-nonmass-action](https://github.com/ivan-fr/crnt-nonmass-action/tree/26dc79e9e81b47084dd7ad46297372b05399de06)。

后续工作是为每个网络单独记录方程、参数范围、平衡点和稳定性判据，检查 `sorry`、外部假设和与 Atlas `KN-08`、`KN-15` 的重复。

### 7. 稠合芳烃的配对计数

准备形式化有限 acene 图上的配对计数，并单列与 Lieb 结果连接的桥接命题。图论匹配数、化学图解释和电子结构结论必须分开记录。若桥接使用外部定理，应把它列为显式依赖，不能把图上的计数直接写成分子基态定理。

灵感来源：[chem-conj](https://github.com/Bombatomica64/chem-conj)。它与 Atlas `CG-06` 和 `MB-13` 有潜在关系，入库前需要做声明级去重和依赖公理审计。

后续工作是先形式化路径图和匹配多项式的可计算结果，再决定是否建立到电子模型的桥接命题。

### 8. 动力学控制界

准备从明确的有限动力学模型、控制变量和误差界出发，形式化候选的控制上界或稳定性界。来源摘要还不足以确定一般性，因此理论名称和结论应在读过具体声明后再定。

灵感来源：[kinetic-control-bounds](https://github.com/chlorogenic/kinetic-control-bounds/tree/8397f31d9cb12f7fa79c4979da2a4379f7e5b864)。

后续工作是定位最小 Lean 声明，补齐状态空间、控制律和边界条件，先通过非空实例和极限案例测试，再决定是否建立新的动力学条目。

### 9. Ising 对称性、Gibbs 归一化和聚合物标度恒等式

这组候选应拆成三个小理论：零外场有限 Ising Hamiltonian 的整体翻转对称性、有限构型空间的 Gibbs 权重归一化，以及给定重整化群指数参数化后的 Rushbrooke、Fisher、Josephson 和 Widom 恒等式。最后一组是指数参数的代数推论，不等于从微观模型推出标度律；Flory 平衡方程也应保留其近似模型假设。

灵感来源：[LeSca](https://github.com/PavelShestun/LeSca/tree/593dfcced63065bdc54598d9b5e76525f402bc85)。入库前需与 Atlas 的统计力学和聚合物条目去重，并明确哪些只是辅助恒等式。

## 入库顺序与记录方式

建议先做第 1、2、5 项，因为它们的有限模型边界较清楚。第 3、4、6、7 项需要先完成更细的定义审阅，第 8、9 项适合作为条件性或辅助理论。

每个理论进入 Atlas 前都应经历以下步骤：先在目录中分配永久候选编号；写出独立的 `CoelestisStatements` 命题和非空测试；核对与已有命题的关系；在 `from` 或 `inspired_by` 字段中保留来源仓库、固定提交和声明定位；最后再写本库证明。来源链接只说明启发和可追溯性，不能替代本库的科学审阅、Lean 构建或比较器验证。
