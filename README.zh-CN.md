<div align="center">

# Atlas Coelestis · 天穹图谱

<img src="docs/assets/atlas-coelestis-lean.png" width="360" alt="金色弦月中嵌着晶格，星尘从 := by 延伸至夜空。">

*宇宙，是一场尚未完成的证明。*

[English](README.md) · [理论目录](catalog/) · [交互星图](site/README.md) · [路线图](ROADMAP.md) · [视觉设计](docs/visual-identity.md) · [视觉设计规范](docs/visual-design-system.md)

</div>

---

> *omnis ut est igitur per se natura duabus*<br>
> *constitit in rebus; nam corpora sunt et inane …*<br>
> ——卢克莱修，[《物性论》第一卷，第 419–420 行](https://la.wikisource.org/wiki/De_rerum_natura_%28Titus_Lucretius_Carus%29/Liber_I)

卢克莱修想象自然由物体与它们运行其中的虚空构成。许多世纪之后，伽利略在[《试金者》](https://w2.inters.org/Galilei-book-of-nature)中把宇宙比作一本书，写道它「用数学的语言写成」。Atlas Coelestis 从一种阅读的愿望出发：循着数学思想走进物质科学，也让一段论证的每一步都能够被细细审视。这些古老的思想为项目提供灵感，而我们研究的物理理论各有自己的假设与证据。

理论从来不是孤岛。量子化学中的一个结论，可能扎根于线性代数；关于反应的一个命题，又可能通向热力学。Atlas Coelestis 想要描绘这些联系：收集人们关于物质世界的理论，让假设清晰可见，并为其中的数学论证赋予精确的形式。

项目的名字借自古老的天文图谱。在这里，思想是星辰，研究领域是星座，而连接它们的线，是需要我们仔细辨认的关系。Lean 是我们目前用来检验证明的工具；理论目录则希望能够独立于某一种形式语言而存在。

上方的弦月里藏着一小片晶格，提醒我们关注的物质世界。在 Lean 中，`:= by` 可以开启一段逐步展开的证明。星尘从这里延伸出去，指向尚待我们理解的理论、写下的定义和完成的证明。「宇宙，是一场尚未完成的证明」是我们对探索的邀请。

## 此刻的图谱

这是一个早期的形式化项目：从理论化学出发，逐渐延伸至一般化学、物理和材料科学。55 个方向都已编好目录，共 662 条理论，其中大多数尚待形式化。[路线图](ROADMAP.md)记录了计划覆盖的方向；**出现在路线图或目录中，并不意味着该理论已经形式化完成**。

- [`catalog/`](catalog/) 收录理论、数学设定、形式化状态，以及理论之间的链接。作者、年份和链接在核实前仍是草稿。
- [`scripts/graph.py`](scripts/graph.py) 把这些链接读成一张有类型的知识图谱。一条理论可以*依赖*另一条，*推广*它，*近似*它，或与它*等价*。脚本检查推导顺序无环，追溯一条理论建立在什么之上、又衍生出什么，并列出前置已经形式化、可以着手证明的理论。
- [`Coelestis/`](Coelestis/) 存放项目的 Lean 模块。例如，[DMET 浴维数上界](Coelestis/Embedding/BathDimension.lean)在明确的厄米性与幂等性假设下，证明了一个有限维结果。
- [`CoelestisStatements/`](CoelestisStatements/) 存放经人工审核的命题，[`CoelestisTest/`](CoelestisTest/) 存放对应的测试。`Coelestis/` 中的证明须由 `lake comparator` 确认它证明的正是审核过的命题，才算入库；流程见 [`AGENTS.md`](AGENTS.md)。[变分原理](Coelestis/QuantumFoundations/Variational.lean)（QM-02）是对 FormalChem 已有证明的封装。
- [`docs/census.md`](docs/census.md) 按方向普查物质科学中已有的 Lean 工作；[`docs/libraries.md`](docs/libraries.md) 据此整理出导入清单：123 个库的许可证、Lean 版本、优先级和导入方式。
- [`vendor/FormalChem/`](vendor/FormalChem/) 包含已纳入并移植的 FormalChem 源码。目录也指向 lean_dft 等外部工作，但这些代码**尚未**纳入本仓库；来源和限制见[引入说明](docs/imports.md)。
- [`ROADMAP.md`](ROADMAP.md) 以八个三科交叉方向为起点，展开三个学科；[`docs/design.md`](docs/design.md) 写明技术路线。

[证明来源与版本归档](docs/provenance.md)分别记录形式化覆盖程度、本库贡献和上游文件改动。本库有证明声明的条目也可能是已有证明的封装，或沿用早期项目的成果。`imported` 是目录对来源的标注，并不保证相应代码已经存在于本仓库，也不意味着一个物理理论的所有版本都已被证明。使用前请阅读原始代码和假设。数学证明的结论以明确写出的假设为条件；它本身并不证明物理模型一定符合自然。

## 漫游星图

[在本地打开星图](site/README.md)，沿黄铜外圈转动星盘，放大一座星座。试着搜索 `QM-02`。这一颗星是瑞利–里兹变分原理。它的光沿着几条不同的路，通向价键理论、自洽场与密度泛函理论。

![星河年鉴中，从瑞利–里兹变分原理延伸出的理论分支](docs/assets/almanac-zh.png)

- **星河年鉴**把这些分支铺在一条蜿蜒的星河两岸。点「看分支」换一颗星，或选「全部条目」按年翻阅。年份取各条目所引文献中最早的出版年，流光沿目录中的前置关系行进。两者都不能用来认定发现优先权。
- **溯源、文献年代与证明**让你逐层追问一条理论依赖什么，拖动年份看哪些文献已经出版，或单独查看本库封装、上游证明和仍待形式化的条目。
- **手稿与源码**从一页公式读到完整的 Lean 文件。点「全屏阅读」翻页，再从资料页核对来源。例如 [QM-02](Coelestis/QuantumFoundations/Variational.lean) 封装了 FormalChem 的结果，[EM-02](Coelestis/Embedding/BathDimension.lean) 的浴维数上界则沿用早期项目的证明。
- **星间漫游**藏在指南针里。随机造访一颗未读的星，寻找两条理论之间的航线，用书签连起自己的星座，或下载一幅纪念星图。收藏和阅读记录保存在当前浏览器。

一座星座代表一个研究方向，一颗星代表一条理论。星图有化学、物理、材料科学三个入口。量子力学基础位于化学与物理之间，凝聚态物理位于物理与材料科学之间。靠近星盘中心的统计力学，从三个入口都能找到。每座星座只画一次。

[路线图](ROADMAP.md)按三大学科及其交叉关系组织研究问题，保留 55 个方向的原始编号。物理（32–47）和材料科学（48–55）分别细分为 55 和 32 个可搜索的基础科学主题。试着搜索「超导」或「旋节分解」。这些主题用于导航，只有录入理论清单的条目才会成为星点。虚线圈表示尚待编目的方向。

星座的实线勾勒形状。选中星点后，虚线显示目录中整理的理论链接。`python3 scripts/graph.py export OUT` 可把同一张图谱导出为 JSON，供图工具使用。我们希望将来再加一层从 Lean 提取的图谱，让读者沿着证明实际用到的定义与定理继续探索，并与人工整理的链接分开呈现。

## 构建与探索

项目将 Lean 与 Mathlib 固定在 `v4.37.0-rc2`。脚本需要 Python **3.11 或更高版本**（使用 `tomllib`），不依赖任何第三方包。其余环境要求见[环境与安装](docs/setup.md)，`scripts/doctor.sh` 可以检查本机是否满足。在仓库根目录运行：

```bash
lake exe cache get
lake build
python3 scripts/check_catalog.py
python3 scripts/graph.py ready  # 列出前置已形式化的理论
scripts/check.sh --lean        # 运行 CI 的全部检查
```

首次构建纳入的 FormalChem 可能需要较长时间。目录格式与外部来源可参见[引入说明](docs/imports.md)及 [`scripts/`](scripts/) 中的检查脚本。

## 许可证与致谢

项目采用 [Apache-2.0](LICENSE) 许可证。纳入的第三方工作保留各自的许可证和署名文件；参见 [FormalChem](vendor/FormalChem/) 与[引入说明](docs/imports.md)。
