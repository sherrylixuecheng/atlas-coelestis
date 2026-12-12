<div align="center">

<picture>
  <source media="(prefers-reduced-motion: reduce)" srcset="docs/assets/frontispiece.jpg">
  <img src="docs/assets/scroll.svg" width="100%" alt="Atlas Coelestis · 宇宙，是一场尚未完成的证明。">
</picture>

# 天穹图谱 · 物质科学的 Lean 知识图谱

由 [Lixue Cheng](https://github.com/sherrylixuecheng) 个人发起的开放科学项目

[English](README.md)　·　[完整用户手册](docs/user-manual.zh-CN.md)　·　[从一粒盐出发](#first-visit)　·　[启动星图](#launch)　·　[VR 计划](#vr)　·　[读懂证明](#proof)　·　[星河年鉴](#almanac)　·　[核对状态](#evidence)　·　[参与编纂](#build)

</div>

> *omnis ut est igitur per se natura duabus*<br>
> *constitit in rebus; nam corpora sunt et inane …*<br>
> ——卢克莱修，[《物性论》第一卷，第 419–420 行](https://la.wikisource.org/wiki/De_rerum_natura_%28Titus_Lucretius_Carus%29/Liber_I)

在我们写下第一个方程以前，星辰已运行了数十亿年。

远处，恒星在引力下聚拢成形。近处，盐水在玻璃皿中慢慢蒸发，留下细小的立方体。我们在纸上写下几个符号，试着从中读出一颗星的命运，或一粒盐的形状。

让一束 X 射线照在那粒盐上。波峰与波峰相遇的地方，留下一点亮斑。循着这点光的方向，能看出多少藏在晶体里的几何秩序？

*我是一个唯心的理科生。*<br>
我相信美，相信秩序，也相信那些尚未被写下的联系。<br>
于是，我试着用一门严谨的语言，<br>
描绘这个让我心生浪漫的宇宙。

天穹图谱是我为物质科学编纂的开放理论数据库。一颗星是一条理论，一座星座是一个研究方向。我把理论之间的联系画成知识图谱，再把已有的 Lean 证明系到相应的星上。

我希望，无论在课堂上还是独自读书时，你都能从一粒盐出发，循着一束光找到一个方程，再追问下去。它在怎样的条件下成立？哪一步已经有了证明？哪一步还要回到实验里去看？

<!-- database-summary -->

**55 个研究方向 · 662 条理论 · 666 条目录关系**<br>
其中 [**151 条在所列范围内已有 Lean 证明**](#evidence)，上游完整覆盖 150 条，本库证明 1 条（含 1 条封装）。<br>
**219 条理论**下已[编号 432 条子命题](docs/proposition-candidates/)，其中 0 条有独立人工审核记录。

<!-- /database-summary -->

<img src="docs/assets/chapter-1.svg" width="100%" alt="">

## 卷一　星图

<picture>
  <source media="(prefers-reduced-motion: reduce)" srcset="docs/assets/sky-zh.jpg">
  <img src="docs/assets/tour-zh.webp" width="100%" alt="转动星盘，打开 QM-02 手稿并翻页">
</picture>

[静态星图](docs/assets/sky-zh.jpg)

<a id="first-visit"></a>
### 从一粒盐出发

先在这里做一次纸上实验。两束 X 射线从相邻晶面反射，光程差为 $2d\sin\theta$。取晶面间距 $d=1$ Å、波长 $\lambda=1$ Å，角度从晶面量起。**30° 和 60°，哪个角度满足一阶布拉格条件？**

<details>
<summary>展开计算，看看两种写法是否给出同一个答案</summary>

一阶要求光程差恰好等于一个波长。换到倒空间，同一条件写成 $q=2\pi/d$，其中 $q=4\pi\sin\theta/\lambda$。

| 掠射角 | 光程差（Å） | 散射矢量的模（Å⁻¹） | 一阶条件 |
|---|---:|---:|---|
| 30° | 1 | $2\pi$ | 满足 |
| 60° | $\sqrt{3}$ | $2\sqrt{3}\pi$ | 不满足 |

打开 [FormalChem 的原证明](vendor/FormalChem/ChemPaperLib/MaterialsAndSolidState/Crystallography.lean#L88-L94)，找出两式之间的 `↔`。在所列假设下，把光程差等式两边同乘 $2\pi/(d\lambda)$ 就得到倒空间的等式。Lean 的 `Real.sin` 用弧度，30° 对应 $\pi/6$。

这个等价式只回答两种条件何时一致。某个晶体在该角度能否看到亮斑，还取决于结构因子等物理条件。

</details>

<a id="launch"></a>

### 在自己的电脑上转动星盘

在仓库根目录运行下面的命令。只需 Python 3，数据已随仓库附上。

```bash
python3 -m http.server 8731 --bind 127.0.0.1 --directory site
```

保持终端开启，打开[天穹星图](http://127.0.0.1:8731/?lang=zh)，搜索 `SS-01`。结束时按 Ctrl+C。

<details>
<summary>第一次使用？从下载仓库到点亮公式中的 λ</summary>

下载并解压仓库，或克隆到本地。在含有 `site/` 的根目录打开终端，运行上方的命令。

若端口已占用，请把命令和本地链接中的 `8731` 一起换成空闲端口。

1. 打开[天穹星图](http://127.0.0.1:8731/?lang=zh)，搜索 `SS-01`，或直接翻开[布拉格衍射手稿](http://127.0.0.1:8731/?lang=zh&star=SS-01)。
2. 点「数学实验室」，保持晶面间距为 1 Å，把入射角从 30° 拖到 60°。看图下方的等号变成不等号。
3. 点「公式与 Lean」，点选 λ，找出 Lean 里的 `lam`。浏览器只做数值演示，Lean 证明可在[本地构建](#build)时检查。

</details>

<details>
<summary>同一颗星，四种读法 · 星图、年鉴、藏书阁与私人书房</summary>

点弦月或手稿上的「观象台」，选中的条目会随你进入下一处。**星图搜索理论，观象台搜索工具。** 遇到陌生的名字，把鼠标停在上面，或按 Tab 移到按钮上。手机上点 **?**，可按空间查阅说明。

| 你想知道什么 | 从哪里开始 |
|---|---|
| 哪些理论用到了它？ | [天穹星图](http://127.0.0.1:8731/?lang=zh&space=atlas&star=SS-01) → 理论涟漪，沿目录中的依赖逐层往后读。 |
| 引用的文章是哪一年出版的？ | [星河年鉴](http://127.0.0.1:8731/?lang=zh&space=almanac&star=SS-01) → 选年份，再点标题带走这条理论。 |
| 谁证明了什么，条件写在哪里？ | [藏书阁](http://127.0.0.1:8731/?lang=zh&space=library&star=SS-01) → 点摊开的手稿，进入 Lean 证明室。 |
| 我上次读到哪里？ | [私人书房](http://127.0.0.1:8731/?lang=zh&space=study&star=SS-01) → 点手稿回看足迹，点羽毛笔写批注。批注保存在当前浏览器，可以导出。 |

| 藏书阁　·　书架、手稿、月窗与浑天仪 | 私人书房　·　给今天的问题留一页纸 |
|:---:|:---:|
| [![藏书阁长廊，四个星标对应四处入口](docs/assets/shelves-zh.jpg)](docs/assets/shelves-zh.jpg) | [![私人书房的案头物件与手记](docs/assets/study-zh.jpg)](docs/assets/study-zh.jpg) |

[如何读年份](#almanac)　·　[查看弦月导航](docs/assets/hall-zh.jpg)　·　[读懂图例和工具名](site/README.md#guide)　·　[旧入口去哪了](docs/design/navigation-review.md)　·　[研究方向与路线图](ROADMAP.md)

</details>

<a id="vr"></a>

### 天穹剧场 · Theatrum Coeleste · VR 扩展计划

我想把那一粒盐带进观象台。抬起头，晶体的衍射斑点洒满穹顶。伸手轻触其中一个光点，低头时，案上的手稿恰好翻到了布拉格定律那一页。

二维星图已经接入[共用的空间接口](docs/spatial-extension.md)。我打算先在电脑上试着把星图立起来，再用 WebXR 做一个坐着就能观星的原型。戴上头显后，我想先沿着一条命题翻到它的 Lean 源码。坐在案前，能不能舒舒服服地读清每一个假设？再抬头时，还能不能找到来时的那颗星？

**目前尚未开放头显体验。** 现在可以先在[二维星图](#launch)上走一遍这条路。

<a id="proof"></a>

<img src="docs/assets/chapter-2.svg" width="100%" alt="">

## 卷二　一页证明

**瑞利–里兹变分原理**　对有限维厄米矩阵 $H$，任取一个非零试探态 $\psi$，它给出的能量都不会低于基态能量。这个界可以取到。

$$
\lambda_{\min}(H) \leq
\frac{\operatorname{Re}\langle\psi,H\psi\rangle}{\lVert\psi\rVert^2}
$$

[阅读 Lean 证明](Coelestis/QuantumFoundations/Variational.lean#L26-L41) · `QM-02` 在本库封装了 FormalChem 的结果。

同一页手稿里，有两个值得分开追问的问题。[`QM-02.1`](Coelestis/QuantumFoundations/Variational.lean#L26) 给出变分下界，[`QM-02.2`](Coelestis/QuantumFoundations/Variational.lean#L33) 证明该下界可达到。命题审核仍待完成。

<details>
<summary>循着一个概念，或循着一行证明</summary>

[在本地打开星图](#在自己的电脑上转动星盘)后，翻到 [`QM-02`](http://127.0.0.1:8731/?lang=zh&star=QM-02)，展开「旁注与概念 → 相关概念」。沿着「基态能量」去读 `DF-05.1`，看看同一个物理量在另一篇手稿里如何出现。概念定义与讲解各自标明审核状态。

若想知道一条命题后来被谁用过，打开 [`MB-05.1`](http://127.0.0.1:8731/?lang=zh&star=MB-05.1)，点「查引用 → 直接引用它的已编号证明」，就能找到自然轨道的证明 `MB-06.1`。这里的连线来自 Lean 证明项。星图上的前置关系则由编者标注，供读者安排阅读次序。

</details>

<details>
<summary>翻开手稿，核对命题、测试与上游证明</summary>

![瑞利–里兹变分原理手稿，左页为公式与批注，右页为 Lean 源码](docs/assets/folio-zh.jpg)

这就是瑞利–里兹变分原理的有限维版本。对照[命题](CoelestisStatements/QuantumFoundations/Variational.lean)、[测试](CoelestisTest/QuantumFoundations/Variational.lean)和[证明](Coelestis/QuantumFoundations/Variational.lean)，可以看到本库如何把 [FormalChem](vendor/FormalChem/ChemPaperLib/QuantumChemistry/VariationalPrinciple.lean) 的最小特征值写成下确界，复用上游证明。这个例子在目录中标为 `wrapper`。

[氢分子离子的分子轨道](catalog/11_Bonding.toml)和 [Hartree–Fock 方程](catalog/03_MeanField.toml)有什么共同之处？在「天穹星图 → 双星对读」选好 `CB-01` 和 `MF-02`，先并排读两篇手稿，再切到[知识血缘](docs/assets/pair-zh.jpg)。沿着目录标注的两条前置关系往回走，会遇到同一条不等式，`QM-02`。

</details>

<details>
<summary>本征值不变，瑞利商还能低于最小本征值吗？</summary>

在 [`QM-02` 手稿](http://127.0.0.1:8731/?lang=zh&star=QM-02)的「数学实验室」里把试探角调到 45°。切到「假设的边界」，让「厄米性」处于未勾选状态，保留非零试探态。

固定单位向量 $\psi=(1,1)/\sqrt{2}$。对角矩阵 $H=\mathrm{diag}(0,1)$ 给出 $H\psi=(0,1)/\sqrt{2}$，瑞利商为 ½。把右上角的 0 改成 −2，矩阵仍是上三角矩阵，本征值仍为 0 和 1。此时 $H\psi=(-2,1)/\sqrt{2}$，瑞利商变成 −½。

在 [`rayleigh_ritz`](Coelestis/QuantumFoundations/Variational.lean#L26-L31) 中，`hψ` 要求试探态非零，`hH` 要求矩阵厄米。第二个矩阵不满足 `hH`。这个例子说明，直接删去厄米性，原来的下界就可能失效。

再读下一条 [`rayleigh_ritz_attained`](Coelestis/QuantumFoundations/Variational.lean#L33-L41)。第一条对每个非零态给出界，第二条证明存在达到这个界的单位向量。

</details>

<a id="almanac"></a>

<img src="docs/assets/chapter-3.svg" width="100%" alt="">

## 卷三　星河年鉴

在[理论谱系](docs/assets/annual-zh.jpg)里，有些光点会逆流而上。年份取自条目所引文献中最早的出版年，光点则从前置理论流向依赖它的理论。一本讲解基础理论的教材，可能比应用它的论文晚出版几十年。

<details>
<summary>展开年鉴图版，沿时间长河读懂 1913 年与星图连线</summary>

![星河年鉴将 SS-01 定位在所引文献的出版年 1913 年](docs/assets/river-zh.jpg)

从 [`SS-01` 的 1913 年](http://127.0.0.1:8731/?lang=zh&star=SS-01&space=almanac)出发，试试两种读法。沿河望去，横轴上相同的距离代表相同的年数。点「按年播放」，每个有文献记录的年份会停留同样久，稀疏的早年也有了细读的时间。

如果想知道一条理论何时被收入星图，打开[项目历史](docs/assets/history-zh.jpg)。「双重纪年」并列文献出版与目录记录，「星图版次」可以逐版查看变化、导出图版。

[目录](catalog/)由人工标注依赖、推广、近似和等价关系。[图谱工具](scripts/graph.py)可以沿这些关系查找前置与后续理论。「藏书阁 → Lean 证明室」里的[证明的内部星空](site/README.md#at-the-desk)另有一套连线。[离线脚本](scripts/export_interior.py)从选读的 Lean 证明项中提取定理和公理的引用，最多展示两层。

</details>

<a id="evidence"></a>

<img src="docs/assets/chapter-4.svg" width="100%" alt="">

## 卷四　编纂进度

<!-- catalogue-counts -->

![已编目 662，有审核记录 0，本库证明 1，上游证明 150](docs/assets/progress-zh.svg)

<details>
<summary>展开数据库明细与计数方法</summary>

| 已编目条目 | 本库理论陈述已审 | 本库证明¹ | 上游证明² |
|:---:|:---:|:---:|:---:|
| **662** | **0** | **1** | **150** |

| 其余条目的状态 | 条目数 |
|---|---:|
| 上游部分覆盖 | 64 |
| 仅有命题（含上游） | 9 |
| 待形式化 | 438 |
| 存疑 | 0 |

每个目录编号只计一次。本库 `proved` 条目列出 **2 个不同的 Lean 定理名**。一个条目可对应多条声明，也可引用多个库。上游有些来源只定位到文件或模块，因此无法据此统计全部独立定理。

目录引用了 **719 条按引用键去重的[文献记录](catalog/refs/)**。每条依赖、推广、近似或等价记录计作一条目录关系。[双语讲解](catalog/explain/)已写 **312 篇**，其中 **0 篇**有讲解审核记录。讲解和命题分别审核。

子编号按声明映射计数，含 **430 条定理或引理**和 **2 条仅陈述的 Prop 定义**。同一理论可有多条子命题。条件性结论和局部结果也可编目，编号不代表整条理论已有证明。

[证明快照](site/README.md#proof-snapshot)收录 **430 个不同的已编号 Lean 声明**，其中有 **30 条直接引用**连接这些声明。每对引用方和被引用方只计一次。[双语概念库](concepts/)收录 **8 个概念**，其中 **0 个**有独立审核记录。

</details>

<!-- /catalogue-counts -->

每颗星都有一个固定的[目录编号](catalog/)，记录的是某一设定下的理论或结果。证明覆盖按该设定统计，命题审核另计。

<details>
<summary>怎么看统计数字、证明状态与星图连线？</summary>

在[固体物理目录](catalog/48_SolidState.toml#L10-L13)里，`SS-04` 把 `SS-01` 列为前置，但自己的状态仍是 `todo`。沿线可以找到阅读线索。判断证明覆盖到哪一步，要读条目本身。

| `status` | 下一步看什么 |
|---|---|
| `todo` · `stated` | 待形式化或已有命题。命题文件里的 `sorry` 是占位符。 |
| `imported-statement` · `imported-partial` | 沿 `from` 核对上游只给出了命题，还是证明了部分结论。 |
| `imported` | 在上游证明中核对假设和结论是否适合你要用的情形。 |
| `proved` | 查 `contribution` 和 `by`，区分直接证明、推导、封装和早期工作。 |
| `disputed` | 先读 `note` 里的争议。 |

Lean 检查证明是否推出写下的命题。命题是否忠实表达物理问题，需要另查原始文献和 `reviewed` 人工审核记录。

各盘以编目总数为满刻度，按条目计数，几项可以重叠。「有审核记录」统计已陈述或已证明且填写了 `reviewed` 的条目。¹ 本库 `proved` 包括封装与沿用的证明。² 上游仅计 `imported`，不含部分覆盖和仅有陈述的条目。运行 `bash scripts/check.sh` 可更新两版读数。详见[来源说明](docs/provenance.md)、[形式化工作普查](docs/census.md)和[库清单](docs/libraries.md)。

</details>

<details>
<summary>翻阅书架 · 已引入与正在考察的 Lean 库</summary>

本库所依托的 Lean 库。每条柱表示该库为目录提供的条目数；横线下方是已普查、尚未导入的库。移植中的每处修改见[导入说明](docs/imports.md)。

<!-- library-shelf -->

![9 个库已导入或移植中；尚未导入：下一批 12，之后 33，选择性或参考 43，待许可 27](docs/assets/libraries-zh.svg)

<details>
<summary>查看数字表</summary>

| 库 | 方式 | 上游已证 | 部分 | 仅命题 | 领域 |
|:--|:--|--:|--:|--:|--:|
| FormalChem | 已收录 | 91 | 7 | 10 | 23 |
| lean_dft | 已收录 | 39 | 20 | 0 | 12 |
| physlib | 已收录 | 13 | 31 | 0 | 10 |
| stoodfast-lean | 已收录 | 6 | 9 | 0 | 8 |
| fqchem | 已收录 | 2 | 5 | 0 | 6 |
| Mathlib | Lake 依赖 | 4 | 3 | 0 | 4 |
| Englib | 已收录 | 0 | 1 | 0 | 1 |
| LeanCondensedMatter | 已收录 | 0 | 1 | 0 | 1 |
| wallpaper-groups | 已收录 | 1 | 0 | 0 | 1 |

尚未导入: 下一批 12，之后 33，选择性或参考 43，待许可 27

</details>

<!-- /library-shelf -->

</details>

## 致意

这张天穹图谱是在阅读许多开放项目的过程中慢慢生长出来的。我感谢那些愿意把数学、代码、想法和耐心分享给大家的人。它们启发了我想做的事，也让我不断思考，该怎样记录一条证明。

[Mathlib](https://github.com/leanprover-community/mathlib4) 给了这张图谱许多共同的数学语言。[FormalChem](vendor/FormalChem/)、[lean_dft](vendor/lean_dft/)、[Physlib](vendor/physlib/) 和其他许多库，已经形式化了大量我们可以连接和探索的结果。区分命题与证明的工作方式，也受到 [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) 和 Lean comparator 的启发。

[形式化工作普查](docs/libraries.md)收录了更多值得认识的项目。[引入说明](docs/imports.md)和各条目记录了本项目所用工作的来源、版本、许可证与改动。我希望读者沿着星图走下去，最后也能找到每个结果背后的人和项目。

<a id="build"></a>

## 构建与参与

这张图谱欢迎细致的贡献。澄清一个假设、核对一条文献、找到已有形式化工作、审核一条命题，或完成一个证明，都能让它更清晰一些。

<details>
<summary>配置环境、构建 Lean 与检查目录</summary>

项目使用 Lean 和 Mathlib `v4.37.0-rc2`，脚本需要 Python 3.11 或更高版本。环境要求见[安装说明](docs/setup.md)。

```bash
lake exe cache get
lake build
python3 scripts/check_catalog.py
python3 scripts/graph.py ready
```

首次构建 Lean 项目可能需要较长时间。[AGENTS.md](AGENTS.md)介绍命题审核、证明准入和各类改动所需的检查。[引入说明](docs/imports.md)记录第三方工作的来源及许可证。

</details>

## 许可证

项目采用 [Apache-2.0](LICENSE) 许可证。纳入的第三方项目保留各自的许可证和署名。

<p align="center">
  <img src="docs/assets/ex-libris.svg" width="440" alt="Ex Libris · Atlas Coelestis">
</p>
