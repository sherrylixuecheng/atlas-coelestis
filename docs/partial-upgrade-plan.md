# Partial 清理与父条目升级计划

## 目的

Atlas 当前同时记录三类成果：本地 Lean 证明、上游形式化的导入，以及连接这些结果的局部扩展。`proved-partial` 表示父理论仍有未覆盖范围，不能直接理解为“证明失败”或“证明质量较低”。本计划的目标是把最接近闭合的十条主线逐一收束，形成可复核的完整版本，同时保留原始理论中尚未形式化的部分。

这里的“升级”有严格含义。只有在一个明确写出的有限版本内，定义、假设、主结论、关键组装步骤、测试、比较器和目录记录全部闭合，才允许把该版本标为 `proved`。如果原始理论仍有明显未覆盖内容，应新建一个带版本范围的子条目，或继续保留父条目的 `proved-partial`，不能用局部结果掩盖范围差异。

## 现状基线

以 2026-12-20 当前目录为准，目录中有：

- `proved` 1531 条
- `proved-partial` 87 条
- `imported-improved` 155 条，其中 151 条标为 `coverage = "partial"`
- `imported-statement-extended` 7 条，其中 3 条标为 `coverage = "partial"`

明确标为 partial 的父条目合计 241 条。逐项分流见 [partial-upgrade-triage.md](partial-upgrade-triage.md)。

87 条 `proved-partial` 共登记 694 个交叉命题，84 条列有草稿模块。这说明项目已经积累了大量基础结果，但父条目的缺口主要集中在四类：

1. **组装缺口**，已有引理，缺少把它们接成父命题的文件。
2. **范围缺口**，当前只证明了有限维、局部、周期或特殊几何版本。
3. **物理假设缺口**，关键假设在 Lean 中被显式使用，但尚未从完整模型推出。
4. **准入缺口**，文件已经存在，但还没有完成目录、测试、比较器或来源记录。

## 首批十条主线

排序依据是已有证明距离、剩余工作的局部性、假设是否透明、是否能定义一个科学上诚实的闭合版本，以及是否能避免重新形式化大型外部理论。

| 优先级 | 父条目 | 建议先完成的闭合版本 | 当前主要缺口 | 升级判断 |
|---:|---|---|---|---|
| 1 | **FL-06** Stokes 球阻力 | 给定球外显式经典 Stokes 场，证明方程、不可压缩、无滑移、远场条件和牵引积分 | 当前版本已接近闭合，唯一性另列版本 | 最有希望直接从 `proved-partial` 升级到“显式场版本 `proved`” |
| 2 | **PS-15** Frank 弹性能 | 有限维 director-gradient 不变量分类，加上矩形区域的 saddle-splay 面通量公式 | 一般区域边界公式、缺陷和手性项 | 先冻结为“无缺陷、非手性、矩形区域版本” |
| 3 | **PL-11** Grad–Shafranov | 开集上的轴对称局部平衡，非零横向磁通梯度，连通 level set 上的 flux-function 结论 | 全局磁面、临界点、轴上的正则性 | 可形成严格的“局部横截版本”，不宣称全局 MHD 定理 |
| 4 | **BS-20** Nielsen–Martin stress | 有限维 (C^2) 非简并基态族的 Hellmann–Feynman stress identity | 周期多电子无界算符、应变 Hamiltonian 构造、Pulay stress | 先升级有限维抽象版本，周期环版本另列为扩展 |
| 5 | **GR-27** Hawking area | 固定规则 generator family 上的 Raychaudhuri 面积单调性 | 从渐近可预测时空推出几何对象、一般 cuts 和 joining generators | 先完成“给定 horizon transport laws 的面积版本” |
| 6 | **AC-16** Bondi accretion | 等温或固定 (gamma) 的无量纲 Mach profile、sonic point、质量流率公式 | 全球物理解的存在唯一性、远场匹配、(gamma=5/3) 极限 | 先拆出“已给定光滑 transonic profile 的闭合版本” |
| 7 | **MR-15** Shockley–Queisser | 完整 Planck flux 数据作为输入，证明电压优化和有限/无界窗口内的最大值条件 | 光子通量推导、band-gap 最优性、数值极限和非辐射复合 | 先明确有限 cutoff 版本为 full，原始无限版本继续 partial |
| 8 | **CD-11** Nagaoka | CAR 一洞模型、显式配置图连通性和 sign-definite hopping 下的 Tasaki 型结论 | 一般格点连通性、总自旋算符识别、全局 CAR 投影 | 只在假设写入命题后升级条件版本，不能宣称一般 Nagaoka 定理 |
| 9 | **PS-11** reptation | 固定 tube、Gaussian chain、Rouse friction 和给定 renewal model 下的 (N^3)、(N^{-2}) 标度 | renewal/diffusion 机制的物理推导、constraint release、实验 (N^{3.4}) | 可升级为“规定 renewal 模型版本”，原始物理理论仍 partial |
| 10 | **PS-21** Percus–Yevick | 三维硬球、给定 core polynomial closure 下的 OZ 解析解与 compressibility route | closure 的物理有效性、virial route 和其他势 | 先完成代数/积分方程版本，明确 closure 是输入而非推导结果 |

### 明确排除在首批之外的条目

- **CP-03** 目前有上游候选但 Atlas admission 仍未闭合，且移植支持文件有错误。先做来源和许可证核对，不列入升级目标。
- **QF-21** 仍缺 Coleman–Mandula 的解析和算子论核心步骤，不能用有限运动学障碍替代父定理。
- **QI-125** 还缺一般 commuting stabilizer rows 的综合算法，单 Pauli 行约化不足以升级父条目。
- **EA-14** 的一般椭球 Eshelby 结果仍是实质性 PDE 缺口，不适合与局部球形结果混合升级。

## 每条主线的执行模板

### 工作树与快照边界

并发审阅或形式化工作进行时，升级审计以 `HEAD` 的已提交目录和已提交
Lean 文件为基线。工作树中的目录、声明、证明或测试改动只能作为待审材料，
不能用于宣称已验证的快照或升级状态。只有在相关文件稳定后，才运行生成器并
把生成结果与同一提交一起核对。发布站点构建使用
`ATLAS_RELEASE_SNAPSHOT=1 scripts/build_pages.sh ...`，该模式拒绝脏工作树和
未跟踪文件。

### 第一步：冻结范围

为每个条目新增或更新一段双语 scope block，至少写清：

- 数学对象和所在空间
- 所有物理假设
- 结论的精确版本
- 明确不覆盖的内容
- 是否为 local、finite-dimensional、conditional 或 imported scope

范围冻结前，不得把已有交叉命题改成父条目的完整证明。

### 第二步：做覆盖矩阵

为每条主线建立一个小表：

| 组件 | 对应命题 | Lean 文件 | 状态 | 还缺什么 |
|---|---|---|---|---|
| 定义 | `ID.x` | statement file | complete/pending | ... |
| 假设一致性 | `ID.y` | test file | complete/pending | ... |
| 核心引理 | `ID.z` | proof file | complete/pending | ... |
| 主定理组装 | 新命题 | proof file | pending | ... |
| 来源锚点 | `library:Module#name` | catalogue | checked/pending | ... |

同一个 Lean 文件含有多个命题时，必须逐声明核对，不能按文件整体判断为完成。

### 第三步：只补最短的闭合路径

证明作者只处理覆盖矩阵中的缺口。不要为追求一般性同时加入：

- 新的抽象类型层
- 尚未使用的连续极限
- 额外物理解释
- 与当前父条目无关的推广

如果缺口是外部物理推导，应保留为显式假设或新建 `conditional` 版本，而不是用 `sorry` 或未记录的定义隐藏它。

### 第四步：验证与入库

每条主线完成后按以下顺序执行：

1. statement、proof、test 三个文件定向构建。
2. `#print axioms` 只允许 `propext`、`Classical.choice` 和 `Quot.sound`。
3. 运行本机 comparator，Linux sandbox comparator 另记为待完成或通过。
4. 更新 proposition review、来源锚点和模型署名。
5. 运行 `check_catalog.py`、`check_proposition_review.py` 和 `check_proposition_history.py`。
6. 只有闭合版本的所有命题都完成时，才改变该版本的 status 或新增 full child entry。

## 父条目升级规则

### 可以升级为 `proved`

同时满足：

- 条目 scope 已冻结
- scope 内的所有命题都有独立编号
- 关键组装定理已证明
- 依赖和来源锚点已记录
- statement、proof、test 均通过定向构建
- comparator 已接受
- 物理假设没有被隐藏在定义中
- note 明确写出 scope 外内容

### 必须继续保留 `proved-partial`

出现以下任一情况：

- 仍缺父理论的核心结论
- 关键物理假设只被假定，没有来源或推导
- 只完成局部几何、有限维或特殊模型
- 仍有未验证的 draft module 影响主结论
- 只有上游声明，没有逐声明核对来源

### 不应通过改名解决的问题

如果完成的是一个诚实的缩小版本，应新建类似以下的版本化条目：

- `FL-06-classical-explicit-field`
- `BS-20-finite-dimensional-stress`
- `PS-21-hard-sphere-compressibility-route`

具体编号仍需按项目编号规范分配，以上名称只是计划中的 scope label，不是正式 ID。

## 建议批次

### Batch A：最接近闭合的四条

1. FL-06
2. PS-15
3. PL-11
4. BS-20

目标是完成 scope freeze、覆盖矩阵和主组装命题。它们已有最明确的局部数学结构，适合先验证升级流程。

### Batch B：条件模型闭合

5. GR-27
6. AC-16
7. MR-15

这组三条需要更严格地区分“模型内定理”和“物理模型的来源推导”。优先完成有限或给定 profile 的版本，再决定父条目是否保持 partial。

### Batch C：依赖较重的物理模型

8. CD-11
9. PS-11
10. PS-21

这组三条要先把隐含假设显式化。若组装依赖仍未闭合，就登记局部版本并保持父条目 partial，不追求表面上的 full 数量。

## 质量门槛与成功标准

首批十条完成后，成功标准不是把十个旧 ID 全部改成 `proved`，而是：

- 每条都有一份可读的 coverage matrix
- 至少四条形成明确的 scope-closed `proved` 版本
- 其余条目的未覆盖范围都在目录中具体列出
- 不再把“支撑命题已证明”误报为“父理论已证明”
- proof queue、catalogue、proposition review 和 README 的统计一致
- 每个局部结果都能追溯到 Lean 声明、来源和作者

这会把 Atlas 从“partial 数量不断增加的证明池”推进到“有明确升级路径的物质科学形式化数据库”。
