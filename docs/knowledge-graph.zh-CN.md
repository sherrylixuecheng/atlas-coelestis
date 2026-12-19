# Atlas 知识图谱

[English](knowledge-graph.md) · 简体中文

图谱区分人工编纂的科学关系、明确登记的命题前提，以及 Lean 导出记录的引用。共享辅助引理只是检索信号，不会自动产生目录边。以下命令均读取一个**已提交的数据版本**，不修改 Lean 源码、目录记录、证明快照或网站。

<a id="reproduce-a-run"></a>
## 复现一次运行

在仓库根目录使用 Python 3.11 和 Git，选择一个**尚不存在**的输出目录。

```sh
python3.11 scripts/kg_run.py --rev HEAD --out build/kg-run
python3.11 -m unittest discover -s tests -p 'test_kg*.py'
```

可用 `a0bcbda1` 等提交代替 HEAD 固定输入。发布结果时，同时保留分析代码版本和输入版本。只有所有请求阶段的版本与基本计数一致，才写入 `run.json`。阶段失败后应检查输出，在新目录重试。本运行核对已有导出，不重新构建 Lean，也不认证科学范围。

| 阶段 | 从此开始 | 核对内容 |
|---|---|---|
| P0 · [证据导出](#evidence-export) | export/validation.json | JSON、GraphML 和 CSV 中的类型化节点与边；结合 compiled-references.csv.gz 阅读完整导出覆盖。 |
| P1 · [结构](#structural-analysis) | structure/structure.json | 方向混合、PageRank、介数、核、社群和有向前提深度。孤立理论仍可能有 Lean 证明。 |
| P2 · [对照](#comparison-with-compiled-references) | compare/summary.json | 直接引用、有序父理论对、领域不交的重叠、换边、来源对照和审核表。对照键应与审核者隔离。 |
| P3 · 探索 | explore/study.md 和 explore/exploration.json | 前提分支、审核候选、作者计算和待完成理论队列。 |

流程不依赖第三方包。可选的十种子 Leiden 分析是独立研究脚本，不属于本运行，见[可选 Leiden 敏感性研究](#optional-leiden-sensitivity-study)。

<a id="explore-without-writing-back"></a>
## 探索而不回写

```sh
python3.11 scripts/kg_explore.py --rev a0bcbda1 --target NE-02.8 --known NE-02.3 --out build/kg-study
python3.11 scripts/kg_explore.py --rev a0bcbda1 --target CG-02 --out build/kg-boundary
```

* **学习路径**按请求层级遍历每条明确的 `depends` 分支，先列前提。理论用理论编号，命题用编号命题；已知节点终止所在分支的遍历，彼此独立的步骤可能相邻。空列表只表示没有登记的前提。先展示工作表，再查 JSON 证据和草稿注释。
* **条件扰动**对 CG-02 比较移除末端耦合前后的六个行和与 α + 2β。β = 0 时两矩阵相同。此计算只适用于该例，其他目标仅给出待人工研究的问题。
* **候选关系**在整个数据集排序，与学习目标无关。对于归属唯一的声明，保留由不超过全部不同根的 `--cutoff` 比例（默认 0.01）直接引用的非根定理。辅助引理 h 的权重为 log(N / frequency(h))。两者交集权重除以并集权重得到分数，分母包括只出现一次的辅助引理。每个无序理论对保留正重叠的最佳见证；更多见证可能提高最大分数，同分按编号排序。`catalogue_matches` 在排除已知连线**之前**，统计前 `--top` 项（默认 50）中已有邻接的理论对；单独的候选表排除已有连线。提出关系前须核对见证声明、物理假设与辅助引理作用。未知理论对没有标签，目录重叠不能衡量发现精度。
* **待办顺序**优先列出没有待完成直接前提的 todo 条目，再看其下游 todo 覆盖。它不考虑工作量、专家可用性和未登记前提。排名和学习路线都不修改目录。

阅读分析时先看分母。目录中 A 依赖 B 与证明中 A 引用 B 分别统计。先按完整声明名去重，再把归属唯一的引用投影到理论对；比较分别从目录和证明出发，既显示待核查关系，也保留仅有教学意义的前提关系。

<a id="evidence-export"></a>
## 证据导出

在仓库中使用 Python 3.11 和 Git：

```sh
python3.11 scripts/kg_export.py --rev HEAD --out build/kg-export
```

用提交编号代替 `HEAD` 可复现早期导出。导出器只解析一次版本，读取该提交的目录、书目、来源链接、概念、预审注释和编译引用快照。本地修改与本地 Lean 构建产物不在输入内。

<a id="files"></a>
### 文件

| 文件 | 内容 |
|---|---|
| `graph.json` | 含元数据和核验计数的节点—边图。 |
| `graph.graphml` | 与 JSON 图相同节点、边的 GraphML 投影；`node_id` 数据字段保存稳定图编号。 |
| `nodes.csv`, `edges.csv` | 对应表格；`attributes` 列和结构化证据值包含 JSON。 |
| `compiled-references.csv.gz` | 全部机械提取的声明引用边，编号可连接 `nodes.csv`。 |
| `validation.json` | 版本、模式版本、计数、警告、孤点与覆盖信息。 |

默认投影包含全部节点，仅将数量较大的编译引用边放入压缩附属文件。使用 `--include-compiled-references` 可将其也嵌入每种投影。默认投影中的孤点在附属文件中可能有编译引用边；报告按完整图统计孤点。

<a id="relationships-and-evidence"></a>
### 关系与证据

| 边 | 含义与来源 |
|---|---|
| `in_direction` | 目录理论归属某方向。 |
| `depends`, `generalizes`, `approximates` | 按目录原文记录的有向科学关系。依赖 B 的理论指向 B；推广 B 的理论指向其特例 B；近似 B 的理论指向 B。 |
| `equivalent` | 对称的人工编纂理论关系，仅存一次，`directed=false`。 |
| `has_proposition` | 理论包含永久编号命题；退休编号保留目录墓碑。 |
| `proposition_depends` | 有效命题之间明确登记的前提。 |
| `declares` | 目录将理论或命题映射到具名 Lean 声明。 |
| `compiled_root` | 已提交编译快照中为该理论或命题选定的声明。 |
| `compiled_references` | 从已编译定理证明项到另一选定定理或公理的直接引用。 |
| `source` | 公开站点或命题目录记录的来源或文件选择定位符。 |
| `cites` | 目录书目键与所记标识符；历史署名字段仍为目录元数据。 |
| `indexes` | 编辑建立的概念到理论或命题链接。 |
| `has_assumption_note` | 按命题编号及匹配声明名附加的工作预审记录，保留假设、结论、范围缺口与来源定位原文。 |

每个节点与边均携带仓库证据。文档路径、记录编号或字段用于定位目录和编辑记录。来源节点也可包含固定上游 URL 和声明行号。声明节点在快照内按精确 Lean 名称共享，`compiled` 标志表示是否在公开引用数据中可用。

部分证明快照从选定根做有限展开，保留定理与公理常量。`truncated` 标志保留快照外仍有引用的证据。因此，缺边不证明独立性，编译引用本身也不证明科学前提或等价。

核验检查编号、重复边、端点、目录与网站一致性，以及有证明支持的定理命题之编译根。理论推导顺序、命题前提、编译引用分别检查循环。理论推导检查把前提及被近似理论放在使用它们的理论之前，把一般理论放在特例之前。仅陈述命题不要求编译根。报告列出无人工理论连线的理论，即使它们在其他位置有目录、来源或证明边。预审注释是初步记录，不表示专家认可。导出核验覆盖快照结构与来源。

<a id="structural-analysis"></a>
## 结构分析

运行 `python3 scripts/kg_structure.py --rev HEAD --out build/kg-structure` 写入 `structure.json`。`--rev` 由 `kg_export.load_snapshot` 解析，使用已提交快照而非未提交修改。JSON 排序确定，无时间戳，仅使用 Python 3.11 标准库。

顶点是全部目录理论，包含孤点。简单无向投影包含不同现存理论间的 `depends`、`generalizes`、`approximates`、`equivalent`，折叠方向、关系多重性和重复连线。缺失端点会报告并排除，自环也排除。关系计数统计投影前有效非自环输入。该投影混合不同语义，指标不能证明科学依赖或重要性。

* PageRank 仅使用从依赖方指向前提的有向 `depends` 边：阻尼 0.85，初值与跳转均匀，悬挂质量均匀重分配，L1 容差 1e-12，最多 1,000 次迭代。高分表示在已登记前提中突出；报告是否收敛与迭代次数。
* 介数是无权无向最短路径介数，按不含该顶点的全部可能无序对归一化，不连通对贡献零。K-core 使用同一简单投影，孤点核数为零。
* 方向同配性是无向边端点上的 Newman 分类同配性，以理论 `dir` 为类别；未定义时为 null，孤点不参与。
* 依赖深度是有向依赖图中的最长前提链，根为零。循环及其全部下游顶点未解析，深度为 null；这不表示每个未解析顶点都在循环中。
* 社群使用确定性贪心模块度合并：从单点组开始，每次合并正模块度增益最大的一对，同分按编号。这是基线，并非 Louvain 或 Leiden；可能停在局部最优，不保证连通性或统计显著性。孤点保留单点社群。模块度有分辨率限制，结果受目录覆盖和投影选择影响。

`metrics` 映射理论编号到指标，`communities` 列出各组排序后的编号，`hierarchy` 报告最大已解析深度和未解析编号。这些指标描述目录快照，不是经过验证的研究结论。

<a id="optional-leiden-sensitivity-study"></a>
### 可选 Leiden 敏感性研究

独立研究环境不是标准库脚本的依赖。在隔离的 Python 3.11 环境安装固定的 `research/knowledge_graph/requirements.txt`，运行 `python research/knowledge_graph/leiden_analysis.py --rev HEAD --out build/kg-leiden`。输出记录解析后的提交、包版本、全部种子与社群归属、45 个成对分数和排除的孤点编号。使用上述同一简单无向投影，并对照 `kg_structure.analyze` 检查边数、孤点数和全部有效顶点度数。

Leiden 使用 python-igraph 1.0.0、leidenalg 0.12.0、无权 `ModularityVertexPartition`、`n_iterations=-1`（直至无法继续改善）及固定种子 0–9。孤点不参与聚类和比较，另行报告。方向一致性使用 igraph 的归一化互信息 NMI，比较有效顶点的社群与目录方向标签；稳定性对每对种子分区使用相同 NMI。NMI 越高表示越一致，但只是描述分数，不是显著性检验或科学正确分区的证据。十个种子仅考察优化变异，不衡量缺边、投影、分辨率或方向标签带来的不确定性。模块度存在分辨率限制。

<a id="comparison-with-compiled-references"></a>
## 与编译引用对照

```sh
python3 scripts/kg_compare.py --rev a0bcbda1 --out build/kg-agent-compare
python3 -m unittest discover -s tests -p test_kg_compare.py
```

对照读取同一解析后 Git 版本已提交的 `site/sky.json` 与 `site/interior.gz`。输出记录提交和证明导出的 Lean 工具链。命令使用公开数据，不重新构建 Lean 或更新快照；新运行在输出目录写 CSV 和 JSON。

<a id="one-declaration-several-scientific-contexts"></a>
### 一个声明，多个科学语境

Lean 环境中完整常量名标识声明，应只保留一个有效命题。若需将结果编入其他理论，可向该理论添加 `crosslist = ["RS-09.1", "RS-09.2"]`（如 ES-03）。保留退休编号和迁移说明。交叉列出不会新增命题、前提、证明调用或审核。

类型化导出通过 `crosslists` 将理论连接到有效命题。星图和紧凑理论导出在理论上保留编号。`roots.csv` 中 `parents` 记录归属，`crosslisted_in` 记录额外编入的目录项，任一集合均可连接理论编号以取得方向。只有归属决定主要归因矩阵。`crosslisted_declarations` 对至少有一个额外编入项的匹配声明计一次，不是根总数的额外项。

旧版本可能为同一声明分配多个有效编号，应保留每个归属，不按输入顺序择一。即使一项映射匹配失败，剩余匹配也不能证明唯一归属。严格分析要求与快照完全一致。

<a id="units-and-coverage"></a>
### 单位与覆盖

- 有效编号命题只有在两种导出中的编号与精确 Lean 声明名一致，且编译节点的出边引用完整时，才匹配编译根。空白、缺失、不匹配或截断的根不能支持直接引用结论；排除计数见 `summary.json`。
- 声明是引用数和辅助引理频率的统计单位。同一声明的多个匹配编号保留在 `roots.csv`，只贡献一个声明。多父归属声明仍可参与声明层面对照，但相关调用归因不明确，排除于理论、方向和领域对照之外。
- `direct-calls.csv` 的边是从一个匹配声明的编译证明值到另一匹配声明的唯一有向常量引用。排除自环、间接路径、定义依赖及匹配根以外引用。全文的“调用”和“调用方”均指此类编译引用。
- 只有双方领域集合均非空且交集为空，方向对才算领域不交。矩阵按从行到列统计声明边，包括端点属于同一理论的边。
- 理论对照表比较至少各有一个归属明确匹配根的理论间的有向边，保留目录主语到宾语顺序，如“A 近似 B”为 A 到 B；等价对称处理。这些方向专用于本对照。仅计算距离时，四类编辑关系均作为无向边，使用包括无匹配根理论的完整目录。
- 命题对照表将别名编号折叠到 Lean 名称后比较有向 `depends`，保留原编号对作为证据，也统计折叠为自环的依赖。两种对照均不从编译引用推断科学关系。

对照区分精确重叠、仅目录边、反向证据边，以及双向均无目录边的编译引用。最后一类提供未审核候选。“仅目录”表示匹配快照未观察到直接引用，不排除间接引用、未编号结果调用或无需证明引用的科学联系。

<a id="controls"></a>
### 对照控制

- `null-draws.csv` 默认含有向跨理论对换边链的 199 次抽样。每次接受的交换将 A→B 和 C→D 改为 A→D 和 C→B，禁止自环和重复边，保持每个理论的观察入度与出度。预热每边 20 次提议，抽样之间每边 10 次；`--seed` 指定种子，`--draws` 指定次数。报告均值、范围及加一修正的上下尾比例。链不约束来源或方向混合；抽样是描述性对照，尾比例不是校准显著性检验。
- `helper-frequencies.csv` 统计每个辅助引理由多少匹配根直接引用。`disjoint-field-overlap.csv` 统计非空且不交的方向领域集合内的无序对，报告共享任意依赖、仅共享 `congrArg`、共享其他依赖，以及在 10%、5%、1% 三个全局频率上限（向下取整）下共享至少一个其他依赖的对数。移除来源时，上限保持不变。
- 来源分类使用命题上的明确 Lean 库前缀；无来源的 `Coelestis.` 声明标为本库。不确定或冲突来源归入 unknown 层。`theory-source-controls.csv` 和辅助重叠表均报告同来源、不同来源计数，并对每个已知来源做一次移除分析。当不同声明对连接同一理论对时，该理论对可出现在多个直接引用来源层。来源标签描述编译来源，不证明独立科学证据。

<a id="human-review-material"></a>
### 人工审核材料

`review-blinded.csv` 从每个可用对照层抽取最多 30 个无序理论对，使用指定种子打乱，并随机排列 A/B 顺序。若两个方向都合格，优先引用更多的方向，同分按理论编号。表中含理论编号与标题，并留空科学关系、方向和依据字段。只把此表发送给审核者，单独保管 `review-key.csv`；键表记录有序对及抽样层。样本含对照，供定性审核；文件中没有审核结论或验证结果。共享辅助引理与缺少的人工连线须先经科学评估，才可支持复用或编纂方面的主张。
