# The interactive sky · 交互星图

The checked-in sky is ready to browse. From the project root, run the command below and open [the English chart](http://127.0.0.1:8731/?lang=en). To refresh the underlying data after a catalogue change, run `python3.11 scripts/export_sky.py` first.

仓库已附浏览数据。在仓库根目录运行下方命令，打开[中文星图](http://127.0.0.1:8731/?lang=zh)。只有在更新目录后需要刷新星图数据时，才需先运行 `python3.11 scripts/export_sky.py`。

```bash
python3 scripts/serve_site.py --port 8731
```

If startup reports an undefined object such as `Atlas`, check the first failed script in the browser’s Network panel. The preview server above listens only on loopback and allows a larger queue of pending connections for parallel asset requests.

若启动时报 `Atlas is not defined` 等错误，先在浏览器的网络面板检查最早失败的脚本。上面的预览服务只监听本机地址，并为同时请求的脚本和样式表预留更长的连接队列。

## Proposition orbits · 命题轨道

Open [AN-02](http://127.0.0.1:8731/?star=AN-02&lang=en) and choose **Planetary system**. Select a gold planet to inspect a worked case and its Lean source. Select the central star for the numbered proposition’s proof references. **Neighbours** returns to theory links. Blue planets in the proposition view use only explicit proposition-level `depends`. The reference snapshot can lag behind the catalogue.

打开 [AN-02](http://127.0.0.1:8731/?star=AN-02&lang=zh) 的「行星系」，点金色行星读特例，再点中央恒星追溯该命题的 Lean 引用。顶部可切换中心命题或返回「相邻理论」。DF-05 另有一个数值基准。其他有明确前置命题的条目从「行星系 → 命题轨道」进入。蓝色行星只表示目录中明确登记的前置命题。没有引用快照时仍可读源码。

Gold companions follow the [editorial triage](../docs/proposition-candidates/README.md#special-cases). Keep them separate from permanent IDs and proof edges. When changing the pinned upstream revision, check the source anchors in `js/cosmos.js` against the vendored declarations and run `python3.11 -m unittest discover -s tests -p test_orbit_sources.py`.

金色伴星遵循[编辑筛选流程](../docs/proposition-candidates/README.md#special-cases)，与永久编号和证明依赖边分开维护。更新上游固定版本时，应将 `js/cosmos.js` 的源码锚点与第三方声明逐项核对，并运行 `python3.11 -m unittest discover -s tests -p test_orbit_sources.py`。

## Discover and reflect · 探寻与思考

Selected folios offer Read, Explore, Reconstruct and Lean practice with local drafts and prewritten hints. The site does not execute Lean or provide live AI. In the laboratory, **The limits of assumptions** asks for a conjecture before a curated result, while **Uncharted stars** explain gaps in the catalogue. The Almanac offers historical paths. In My Atlas, readers can record reasons between stops and compare them with catalogue relations. The private study keeps research entries locally and supports JSON backup and import. Share links include reasons only when explicitly selected. See the [user manual](../docs/guides/user-manual.md) and [discovery design](../docs/design/experience.md#discovery).

部分手稿提供阅览、探寻、重构与 Lean 草稿练习，提示由编辑预先写好。网页不运行 Lean，也没有接入实时 AI。数学实验室的「假设的边界」邀请读者先记录猜想，「暗星探索」说明目录空缺。星河年鉴提供历史学习路径，私人星图可记录连线理由并对照已有目录关系。私人书房的研究手记保存在本地，支持 JSON 备份与导入。分享链接仅在主动勾选时包含连线理由。详见[用户手册](../docs/guides/user-manual.zh-CN.md)与[探索设计](../docs/design/experience.md#discovery)。

<a id="guide"></a>
## What does this do? · 这是什么？

On a first visit, **A first reading** walks through search, the folio, λ in **Formula & Lean**, and the full Lean proof. Use `?lang=en&guide=1` to replay on a return visit. Skip it at any step or replay it from **? → Start the SS-01 guide**. Links with `star` or `space` go straight to the requested destination. See the [illustrated tasks](../docs/guides/user-manual.md#task-1).

首次打开时，「第一次读星」带读者搜索 `SS-01`、读手稿、点选 λ 并查看完整证明。回访时可用 `?lang=zh&guide=1` 重播。可以中途跳过，也可从 **? → 开始 SS-01 引导** 重读。带 `star` 或 `space` 的链接直接到达目的地。详见[图解操作](../docs/guides/user-manual.zh-CN.md#task-1)。

Hover over the crescent, a room, a painted object or a tool to read its gloss. Tab focuses controls without activating them. Press Escape to dismiss a visible gloss. Click **?** on the chart, a folio or the Observatory to look up tools without opening them. On a touchscreen the first tap on an object still opens it. Tap **?** first to browse explanations. The **?** key also opens the guide outside text fields on the chart and in the Observatory.

鼠标停在弦月、空间名、画中入口或工具按钮上，可以读到短注。用 Tab 也能逐项查看，Esc 先收起显示中的短注。星图、手稿和观象台都设有 **?**，可按空间翻阅工具说明。触屏上点物件会直接打开，想先了解用途就点 **?**。在星图或观象台，离开输入框后也能按键盘上的 **?**。

| I want to… · 我想… | Look for · 找这里 | What it means · 读法 |
|---|---|---|
| Find a theory · 找理论 | Chart search · 星图搜索 | Try `SS-01`, `SS-01.2`, a title, author or Lean declaration. 可输入理论或子命题编号、名称、作者或 Lean 声明名。 |
| Find a tool · 找工具 | Crescent → Observatory · 弦月 → 观象台 | Search labels or descriptions in either language. 试搜「引理」「批注」或 `Lean`。 |
| Compare two stars · 比较两颗星 | Gemini → Genealogy · 双星对读 → 知识血缘 | Gemini shows both entries and direct prerequisites. Genealogy traces farther back and checks shared Lean references. 前者并排读内容与直接前置，后者追溯更早的共同前提与共享引理。 |
| Understand a line · 读懂连线 | Ripples / Within a proof · 理论涟漪 / 证明的内部星空 | Ripples follows curated dependencies. Within a proof follows recorded Lean references. 前者沿人工标注的依赖，后者沿编译后的证明引用。星座轮廓仅供辨认。 |
| Find unfinished work · 找待补条目 | Terra Incognita / Open ground · 知识疆界 / 未明之地 | Sort by unfinished dependents or inspect prerequisite coverage. 前者看有多少后续工作，后者看前置是否已覆盖。 |
| Check a date · 核对年份 | Almanac → Project history · 星河年鉴 → 项目历史 | Compare publication and catalogue dates. 所引文献出版、理论首创、目录收录可能发生在不同年份。 |
| Read the formalization guide · 读形式化手册 | Study → The Art of Formalization · 私人书房 → 治学之法 | [atlas-lean Agent Skill · 智能体技能](../skills/atlas-lean/README.md) · Read locally, then follow the links to GitHub. 先在书房试读，再去 GitHub 查阅源码。 |
| Export selected notes · 选择导出 | Study → quill → Scholar’s Satchel · 私人书房 → 羽毛笔 → 行囊 | [Personal archive · 个人知识档案](../docs/guides/user-manual.md#scholars-satchel-export-format) · JSON / Markdown |
| Revisit my notes · 找回手记 | Study → quill · 私人书房 → 羽毛笔 | Export Markdown before clearing browser data. 换设备或清空站点数据前先导出 Markdown。 |

**Knowledge graph** is available from the chart’s lower-right Graph control, the Observatory or the folio header. Search an ID, title or catalogued Lean declaration. Select a star to recenter; hover or keyboard focus highlights related edges. Drag a zoomed view and use ◎ to fit. The URL preserves the view and entry for sharing.

**知识图谱 · Knowledge graph**　从星图右下角「图谱」、观象台或手稿页眉进入。输入编号、名称或已编目的 Lean 声明，点选星点可重新定心，悬停或键盘聚焦可突出相关边。拖动放大后的图面，按 ◎ 查看全图。网址保存视图与条目，可直接分享。

* [全图 · Overview](graph.html?view=global)　默认显示全部理论及四类目录关系，保留孤点。星位由目录关系决定。选择星团放大，切换到学科索引可突出分散在不同星团的同方向理论。外围保留没有目录连线的条目。再次点击选中的星，进入局部关系。可勾选跨理论 Lean 引用作为独立图层。The full map retains isolates. It collapses the four catalogue relation types into a simple undirected graph for greedy modularity clustering. A two-level force layout places communities and their members, with inter-community attraction weighted by the square root of the number of bridging pairs. Each cluster takes its label from its highest-degree member. Distances are illustrative. Neither direction labels nor optional Lean links affect positions. Zoom with the mouse wheel, pinch or +/−, pan by dragging or using arrows, and press Home to fit. Select a star twice to open its neighbourhood. The optional Lean overlay collapses direct numbered references to ordered pairs of distinct, uniquely assigned parent theories. It omits truncated roots. Browser Back restores the previous camera and layers. Select a cluster to zoom in, and switch to the subject index to highlight theories of the same direction scattered across clusters. Entries without catalogue links stay on the periphery.
* [科学关系 · Science](graph.html?view=science&star=MB-07.2)　展示两步内的理论。箭头从目录条目指向其依赖、所推广或所近似的理论。等价关系没有方向。The list includes neighbours omitted from the bounded drawing.
* [科学前提 · Scientific premises](graph.html?view=science&star=PS-57.2)　局部图侧栏列出选定命题的前提来源、适用范围和待证条件。点击编号可查看依据。注解来自 `js/kg-premises.js`，待专家复核，不参与图谱布局和依赖计数。Selected propositions have bilingual source notes in the local sidebar. A linked construction may cover only one model. Notes are separate from compiled references and human review. Missing notes imply no assessment.
* [Lean 证明 · Lean proofs](graph.html?view=lean&star=MB-07.2)　左侧引用中心，中心引用右侧。选中理论时从首个精确匹配的编号命题开始。下方或右侧可分批查看快照记录的全部直接邻居。Calls point from caller to referenced declaration. Missing and truncated evidence is labelled.
* [双层对照 · Compare](graph.html?view=dual&star=CE-06.6)　上层是理论关系，下层是编号声明的直接引用。金色虚线仅表示归属。Counts cover the local neighbourhood before display limits. The comparison separates same-order, reverse-only and unlinked theory pairs, excluding ambiguous assignments from that projection.


图谱全图把四类目录关系折叠为简单无向图，以贪心模块度聚类。两级力布局先排社群再排成员，社群间吸引力按桥接理论对数的平方根加权，各团由度数最高的成员命名。距离仅示意，方向标签和可选 Lean 图层不影响位置。滚轮、双指或 +/− 缩放，拖动或方向键平移，Home 适配全图。Lean 图层把直接编号引用折叠成归属唯一且不同的父理论有序对，排除截断根；浏览器后退恢复镜头和图层。

Science shows theories within two steps; arrows point from the catalogue entry to its prerequisite, generalized special case or approximated theory. Equivalence is undirected, and the list retains neighbours omitted by the bounded drawing. Scientific-premise notes in the local sidebar describe sources, scope and pending conditions for selected propositions. IDs link to evidence; `js/kg-premises.js` notes await expert review and affect neither layout nor dependency counts. A linked construction may cover only one model; missing notes imply no assessment.

Lean proof view places callers to the left and references to the right. A theory starts from its first exact numbered match. All recorded direct neighbours can be paged below or at the side. Dual view compares theory relations above with direct numbered-declaration references below; gold dashes indicate ownership only. Counts cover the neighbourhood before display limits; ambiguous assignments are excluded from theory-pair projection.

科学图列表保留有限图面未画出的邻居。Lean 箭头从调用方指向被引用声明，缺失与截断证据明确标注。双层对照计数覆盖显示限额之前的局部邻域，分别列出同向、仅反向与无目录连线的理论对，投影排除归属歧义。

The page reads `sky.json` and loads `interior.gz` on demand. It needs no graph server. All positions are illustrative. See [analysis and evidence boundaries](../docs/knowledge-graph.md).

页面读取 `sky.json`，按需加载 `interior.gz`，不需要图谱服务器。所有位置仅作示意。详见[分析与证据边界](../docs/knowledge-graph.zh-CN.md)。

The 2D star chart offers a **3D** button beside the zoom controls. It opens the desktop spatial preview in the current language. The preview links back to the 2D chart and onward to the VR preview.

二维星图的缩放控件旁有 **3D** 按钮，可按当前语言打开桌面三维预览。预览页提供返回二维星图和前往 VR 预览的入口。

**Knowledge Universe** in [desktop 3D](spatial-3d.html?lang=en&layout=universe) and [seated VR](xr-preview.html?lang=en&layout=universe) switches between Celestial Atlas and Knowledge Universe; the graph sidebar also carries the current entry into it. Select a cluster, visit its most connected theory and follow catalogue links. Unlinked theories stay at the perimeter. Desktop supports dragging to look and scrolling to travel. In a headset, squeeze or open the cluster index from a star card; selecting a target turns it into view without moving the observer. VR requires immersive WebXR and HTTPS or a secure local context.

**知识宇宙 · Knowledge Universe**　[桌面 3D](spatial-3d.html?lang=zh&layout=universe) 和 [坐观星图 VR](xr-preview.html?lang=zh&layout=universe) 都可在「天穹星图」和「知识宇宙」之间切换。也可从知识图谱右栏带着当前条目进入。选择星团，前往连接最多的理论，再沿目录连线探索。未连线的理论保留在外围。桌面端可以拖动环顾、滚轮前后移动。头显中可握压控制器或从星卡打开星团目录，选择后将目标转至视线前方，观察者原地不动。VR 需要支持沉浸式 WebXR 的设备和 HTTPS 或本机安全上下文。

Both views use `layout=universe` and accept `lang` and `star`. The 2D overview and spatial universe share catalogue community membership and hub IDs. A 3D force layout positions each cluster around the observer and arranges its stars in depth. The opening view faces the largest cluster. Small angular offsets separate controller targets. Distances are illustrative. Lean references do not define the clusters. The desktop chart supports free travel. In the seated headset, squeeze or use the star card’s Universe action, then explicitly jump to a hub. This turns the sky without moving the viewer.

**Spatial interface · 空间接口**　[群星之间](spatial-3d.html?lang=zh&star=AN-02.2)可按理论编号、命题编号或唯一的 Lean 声明定位。选中理论后，蓝环行星代表目录明确记载的特例或极限，金色行星代表编辑选例。点击「证明与路径」可以查找两个理论间的最短目录路径，或逐层展开匹配命题的编译证明引用。目录邻边每页显示 18 条，编译引用每页显示 35 条。时光星图按所引文献最早出版年点亮星辰，未纪年另列。

在观象台拖动环顾，WASD 行走，Q/E 转身。也可用屏幕按钮前往藏书阁和书房。点击书脊取书，翻到相邻卷册，点声明返回命题。书房可预览同一理论的二维批注。打开二维研究日志后，可对照并手动追加三维手记。两份记录分别保存在当前浏览器。三维手记沿用旧版数据，并使用浏览器锁保护并发编辑。无 WebGL 时仍可使用阅览目录。在[头显预览](xr-preview.html?lang=zh&star=AN-02.2)勾选「从观象台出发」，用控制器点铭牌换位、取书或回到星空。头显采用坐姿换位，尚待真机验收。

[Between the Stars](spatial-3d.html?lang=en&star=AN-02.2) accepts a theory ID, proposition ID or unambiguous Lean name. Blue-ringed planets mark catalogue special cases or limits. Gold planets identify editorial examples. Open **Proofs & paths** to trace a shortest catalogue route or inspect the compiled references of a matched proposition. The graph shows 18 catalogue edges or 35 direct proof references per page. **Time sky** uses the earliest cited publication year, with a separate option for undated entries.

Drag to look around the observatory. Use WASD to walk and Q/E to turn, or choose a room on screen. Pick a spine, turn to another volume and select a declaration to return to its proposition. The study previews the same theory’s 2D annotation. In the 2D journal you can compare and explicitly append your 3D note. Both originals stay in separate browser stores. Spatial notes retain legacy data and use browser locks to protect concurrent edits. The reading index remains available without WebGL. In [WebXR](xr-preview.html?lang=en&star=AN-02.2), choose **Start inside the observatory** and point at plaques or books. Seated transitions await physical headset validation. See the [scene contract](../docs/design/experience.md#theatrum-coeleste).

Both previews share a 360° field of stars and [Chinese UI titles](js/spatial-titles.js). Open [desktop 3D](spatial-3d.html?lang=zh) or [WebXR](xr-preview.html?lang=zh) in Chinese. New or renamed theories fall back to the original title until translated. Drag to look around, scroll or use W/S to move, and use A/D to strafe. Home restores the initial view. Each controller keeps its own hover target. If leaving VR fails, retry before opening the manuscript.

两个预览共用环绕视点的立体星场。桌面拖动环顾，滚轮或 W/S 前后移动，A/D 侧移，Home 归位。手机拖动环顾，点 ＋/− 前进或后退。头显内选星后，卡片出现在该星下方。悬停环提示控制器即将选中的星点，双手可分别指向不同目标。退出失败时可重试。中文标题按英文原题精确匹配，译名仅作界面导读，不能据此判断命题是否完成人工科学审核。

**Direct links · 直接定位**　[Open the library at SS-01](http://127.0.0.1:8731/?lang=en&space=library&star=SS-01) · [带着 SS-01 进入藏书阁](http://127.0.0.1:8731/?lang=zh&space=library&star=SS-01)。`star` accepts a theory ID, a numbered proposition such as [QM-02.2](http://127.0.0.1:8731/?lang=en&star=QM-02.2), or a unique Lean name recorded for a proposition. 可按理论编号、子命题编号或已登记且唯一的 Lean 声明名定位。 `space` accepts `observatory`, `atlas`, `almanac`, `library` or `study`. Omit it to stay on the chart. `lang=en` or `lang=zh` sets the opening language. 省略 `space` 停留在星盘，省略 `lang` 沿用浏览器内保存的选择。这些参数不会携带私人笔记。

## Across the atlas · 循星而读

在「天穹星图」中切换原图与自然星云，或开启星夜漫游。夜曲、晨曦、暮色与古图只改变配色。沿宇宙尺度可以从全图走到单条理论，再查看可用的 Lean 引用。

In The Celestial Atlas, switch between Charted and Organic layouts or start Guided drift. Nocturne, Aurora, Vesper and Charta change the palette. Cosmic scales leads from the sky to an entry and its available Lean references.

「藏书阁 → 实验室」的万象符号志按物理含义串联公式。同一室的假设图谱和理论极限帮助核对条件。数值演示与 Lean 已证明的结论分别标示。

In Bibliotheca, the laboratory links symbols by physical meaning. There you can explore hypotheses and limiting cases. Numerical illustrations and Lean results have separate labels.

## Observing modes · 观察模式

| Mode · 模式 | What to try | 操作 |
|---|---|---|
| Atlas · 星图 | Rotate the rim, zoom in and select a star. Click the crescent, then Bookplate for Lucretius. | 拖动盘沿，放大后选星。点弦月，再选卷首语，读卢克莱修。 |
| Genesis · 溯源 | Start at `QM-05`. Expand the next layer to reach `QM-01` through `QM-04`. Arrows point toward dependents. | 从 `QM-05` 点「＋ 上溯」，经 `QM-04` 找到 `QM-01`。箭头指向依赖它的理论。 |
| Chronos · 文献年代 | Drag the year slider to light up dated entries through that year. Playback is available when reduced motion is off. | 拖动年份，点亮截至该年已有所引文献的条目。关闭减少动态效果后也可播放。 |
| The Celestial Almanac · 星河年鉴 | Read one family of theories in date order, or jump to a year across the whole catalogue. | 按年阅读一组相关理论，或在全部条目间跳转年份。 |
| Veritas · 证明 | **All** shows the entire catalogue. **All with proofs incl. partial** combines local and upstream results, including partial coverage. **Show all** clears the filter. | 默认显示「全部」条目。「全部有证明的条目（含部分）」合并本库与上游成果，包括部分覆盖。点「查看全部」清除筛选。 |

### The Celestial Almanac · 星河年鉴

The full-screen Almanac plots citation years. Open **Theory families** for the dependency view described here. The chart’s observation menu also opens this view directly. Light flows from a direct prerequisite (blue) to the focus and from the focus to its direct dependents (gold). **Branches** centres another entry. **All entries** restores the full chronology without dependency branches. Select a title to open the manuscript. Pause the light with Ⅱ, or press Escape to return to the previous view.

全屏年鉴按文献年份排星。点「理论谱系」进入下述分支视图，也可以从星图的观察模式菜单直接进入该视图。蓝色流光从直接前置汇入本篇，金色流光从本篇流向直接后续。点「看分支」换一条理论，选「全部条目」则收起分支，按年通览全目录。点标题打开手稿，Ⅱ 暂停流光，Escape 返回上一层。

Both views use the earliest publication year among the references cited for an entry. Entries without a dated reference appear at the end of the almanac and stay dim in Chronos. A textbook may be newer than a paper that uses the underlying idea. A current may therefore run back up the page. Neither dates nor catalogue links establish historical influence or priority.

两种年代视图都取条目所引文献中最早的出版年。缺少文献年份的条目集中在年鉴末尾的「未纪年」，在「文献年代」里保持暗淡。基础理论所引的教材可能比应用它的论文出版得更晚，因此流光有时逆着年代而上。文献年和目录关系都不足以判定历史影响或首创时间。

## Observatory · 观象台

Open the crescent, the Observatory button or the matching control on a folio. The four spaces share the selected catalogue ID. Search in either language. [Earlier tool names](../docs/design/experience.md#finding-a-familiar-tool) still lead to their views. The central seal opens the bookplate. Close the Observatory to return to the chart.

点弦月、观象台按钮或手稿上的同名入口，带着当前条目穿行四处。可用中英文搜索工具，[原来的名字](../docs/design/experience.md#finding-a-familiar-tool)也能直达相应视图。中央印记可读卷首语。关闭观象台回到星盘。

| Space · 空间 | Reading path | 阅读路径 |
|---|---|---|
| The Celestial Atlas · 天穹星图 | Explore the sky and its connections. In Gemini, switch between Side by side and Genealogy without reselecting either entry. | 观星与理论关系。在双星对读中选好两颗星，即可在并排阅读与知识血缘间切换。 |
| The Celestial Almanac · 星河年鉴 | Preview an entry by year, then select its title to carry it across spaces. Play by year gives each dated year equal time. The earliest cited year does not establish priority. Undated records have a separate menu option. | 选年预览，点标题将条目带入其他空间。「按年播放」让每个有记录的年份停留同样久。最早所引文献年份无法判定首创时间，未纪年条目单列。 |
| Bibliotheca · 藏书阁 | [Walk the gallery](http://localhost:8731/?space=library). Drag or swipe, then choose the shelves, open folio, moonlit window or armillary sphere. Arrow keys change stops. Esc returns to the gallery. | [进入长廊](http://localhost:8731/?space=library)，拖动或横滑。点书架查文献、手稿读证明、月窗看待补条目、浑天仪做实验。方向键换位置，Esc 回到长廊。 |
| The Study · 私人书房 | [Enter the study](http://localhost:8731/?space=study) to revisit notes, favorites and history. The illustrated desk and text list open the same tools. | [走进书房](http://localhost:8731/?space=study)回看手记、收藏与足迹。可点画中物件或下方文字清单。 |

Tools prefer the current entry, then the same direction and nearby catalogue links. If a specialized view needs a different entry, it names the substitute. Without a selection, suggestions rotate daily by direction. The brief gold arc records the reader’s movement and can join unrelated entries.

工具优先沿用当前条目，再从同方向或目录中相连的条目里选择。若功能覆盖有限，界面会说明改为展示哪一项。没有选择时，按本地日期轮换方向和条目。换星时短暂出现的金色弧线表示读者的移动，两端可以没有理论关系。

| Tool · 工具 | Reading the sky | 使用方法 |
|---|---|---|
| Ripples of thought · 理论涟漪 | Follow `depends` in layers from the current star. Choose prerequisites or dependents. Arrows follow the direction of exploration. Select an entry to start there, or press Esc to return to the folio. | 蓝色上溯前置，金色探索后续。按最少跳数分层，层间箭头指向探索方向。点条目更换起点，Esc 返回手稿。 |
| Gemini · 双星对读 | Compare two entries, their formalization status, sources and shared direct prerequisites. The shortest route can traverse any recorded relation in either direction. | 左右页可独立换星，比较设定、来源与共同直接前置。最短路径允许双向遍历各种目录关系。 |
| Terra Incognita · 知识疆界 | Rank open entries by distinct unfinished descendants, including indirect ones. The second number counts the direct subset. Open the map to see **all** descendants, including completed ones. | 依赖本项的未完成条目按编号去重，含部分覆盖、仅有陈述及存疑项。第二个数字仅计其中的直接后续。切到涟漪可看全部后续，包括已有证明的条目。 |
| Formula & Lean · 公式与 Lean | Choose an entry, then touch a symbol or focus its key to see matching Lean text. Follow the named result to the proof. | 选择条目，点按公式或用键盘聚焦符号键。点击命题名和行号，跳到证明原文。 |
| Uranometria · 星座图鉴 | Browse 55 engraved plates with illustrative notation, status counts and links to other constellations. | 逐幅翻阅图版，可返回星图定位。题签只作示意，假设以具体条目为准。 |
| Guided voyages · 星间旅程 | Five bilingual itineraries. Only explicitly labelled dependency arrows indicate direct catalogue relations. | 五条双语航线按叙事顺序串联手稿。站间标明直接依赖或叙事转场。 |
| Observation journal · 观测手记 | Notes, questions and the last 100 visits stay in this browser. Export Markdown before clearing site data. | 批注、疑问与最近 100 次阅读保存在当前浏览器。清理网站数据前请先导出 Markdown。 |

The graph is curated in the catalogue. Its edges are not extracted from Lean. The frontier count estimates reach, not how many proofs a new result would complete. Reduced motion removes flights and shows ripple layers immediately.

图谱来自人工编纂的目录，未从 Lean 证明中提取。疆界计数衡量关联范围，无法预测一条新证明能完成多少后续工作。开启系统「减少动态效果」后，镜头直接定位，涟漪一次显示全部层级。

### Reading a formula · 读一条公式

The formula reader covers selected `proved` and `imported` entries. New catalogue entries appear here after their declarations and symbols have been matched to the pinned source. Try `SM-07` and choose β to see its type, positivity assumption and appearances in the partition function. `MD-01` illustrates the scope of a selection. Its declaration concerns a Verlet step with unit Jacobian determinant. Read the enclosing file for section variables, notation and assumptions. The site highlights text and does not run Lean.

公式导读从 `proved` 和 `imported` 条目中选取具名命题。新收录的结果在核对源码版本、声明和符号之后加入导读。部分覆盖、仅陈述、存疑和待形式化项不列入。试在 `SM-07` 中点 β，查看类型、正值条件与配分函数中的出现位置。题签是对所选结论的简写。例如 `MD-01` 展示的是 Verlet 积分步的雅可比行列式为一。原文件中还可能有节变量、记号约定和额外假设。联动采用文本匹配，浏览器不执行 Lean。

- [folio.js](js/folio.js) and [research.js](js/research.js) retain the detailed MathML annotations for QM-02 and QM-04. For other results [concordance.js](js/concordance.js) pairs each ID with a path, line, name, bilingual gloss and notation. A token such as `Z@partitionFunction` displays Z and locates the Lean identifier. A tilde in the target encodes a space. [notation.js](js/notation.js) highlights matching fragments and simple parameter occurrences. Repeated names require manual checks for shadowing.
- FormalChem declarations come from the pinned archive. The line and UTF-16 length delimit the signature, and `body` starts just after the result colon. Other libraries use [excerpts.js](js/excerpts.js), loaded on demand with attribution and the Apache licence. These are declaration excerpts only. The original files and proofs remain at the linked revisions. For MF-02 the selected stationarity equation is in the companion module `HartreeFockAufbau.lean` at the same revision. The four Mathlib links use the revision in `lake-manifest.json`.
- During maintenance, check each named theorem and its proof scope; do not default to the first theorem in a file. After a revision update, recheck paths, lines, declaration boundaries, symbols, glosses and attribution. Compare the selector with the complete status list in `sky.json` and verify every highlight against the source. New entries appear only after their mappings are added.
- 维护时按条目核对具名定理和证明范围，不能默认取文件的第一条定理。版本更新后，重新核对选读路径、行号、声明边界、所有符号、导读与署名。以 `sky.json` 的完整状态清单对照下拉列表，并逐键检查高亮与原文一致。新条目须补充映射后才会出现。

<a id="at-the-desk"></a>
## At the desk · 案头

| Tool | Try it | 试一试 |
|---|---|---|
| Experimentum · 数学实验室 | Explore sixteen models. Switch to Quid Si in the same window to remove a hypothesis with the same slider settings. These calculations illustrate the statements. | 拨动十六个模型的参数，在同一窗口切换到「假设的边界」撤去条件。切换时保留滑块设置。数值示例用于理解命题，证明请读 Lean 原文。 |
| Metamorphosis · 理论变形 | Follow dependencies, generalizations, approximations and equivalences. Compare multiple sources in Variorum. | 沿依赖、推广、近似、等价四类关系读图。在「证明校勘」中对照不同来源的设定。 |
| Within a proof · 证明的内部星空 | Select a theorem and follow up to two layers of theorem and axiom references extracted from compiled Lean proof terms. | 选择定理，追溯编译后的 Lean 证明项引用的定理与公理。最多展示两层，与人工编纂的理论关系分开阅读。 |
| Lean libraries · Lean 藏书 | Highlight a Lean library, explore citations in Bibliography and export BibTeX. Save a route locally in My atlas, share a link or print it. | 将一个库投影到星图，在「文献星河」导出 BibTeX。「私人星图」可在本地保存航线、分享链接或打印。 |
| Armillary sphere · 天文仪器 | Rotate the rings, switch palettes and read an approximate lunar phase. Editions shows selected catalogue revisions and exports SVG plates. | 转动浑天仪，切换昼夜，查看近似月相。「星图版次」可回看选定的目录修订并导出 SVG。 |

### From a star to a proof · 从星点到证明

Search for `SM-01`. As the camera approaches, the clouds resolve into individual stars. Choose **Zoom into proof** or keep zooming to follow the proof of normalization. Escape returns to the chart. In **Fundamenta** search for `mul_one` and light up entries that cite it within two steps.

搜索 `SM-01`，星云渐渐分成星点。点「深入证明」或继续放大，沿着概率归一化的证明追溯引理。按 Esc 返回。「数学基石」可以反查，例如输入 `mul_one`，把两层内引用它的条目投到星图。

**Anatomia · 证明解剖**　The first 13 entries span 13 directions, with 15 proofs and 45 top-level steps. Compare `TH-09` (lever rule), `MD-01` (Verlet step) and `SS-01` (diffraction). The local source is checked in a temporary file. Selected upstream statements and tactics are replayed as anonymous Lean examples against built modules. This records goals for reading and has no bearing on admission. After building dependencies, run `python3.11 scripts/export_anatomia.py` with Lake on PATH to regenerate `site/anatomia.json`. Review the bilingual glosses when tactics change.

首批回放覆盖 13 个方向的 13 个条目，共 15 份证明、45 个顶层步骤。可对读 `TH-09` 的杠杆规则、`MD-01` 的 Verlet 积分步和 `SS-01` 的衍射。脚本在临时文件中插入 Lean 的 `trace_state`。上游条目沿用原命题和 tactic，在已编译的模块环境中以匿名 example 重放。回放只用于阅读，不改变准入状态。更新证明后请重新导出并核对中英解说。

**Genealogy · 知识血缘**　Compare two entries. The shortest catalogue path can follow all four relation types in either direction. Common ancestors follow prerequisite links only. Shared Lean theorems are computed separately from the proof snapshot.

比较两个条目。最短路径可沿四类关系双向行走，共同前置只沿依赖关系上溯，共享的 Lean 定理另从证明快照中查找。「理论引力」按后续或跨领域联系显示星点权重。「未明之地」可筛选前置已覆盖的缺口和孤立条目。指标随目录变化，无法判断证明难度。

**Gravitas** weights the stars by dependents or reach across fields. **Open ground** identifies isolated entries and gaps with covered prerequisites. Counts describe this catalogue and cannot predict proof difficulty.

**The Study · 私人书房**　The ten objects and their text index share one desk. The globe opens the Almanac, the telescope returns to the chart and the shelves open Bibliotheca. The manuscript recalls recent reading, the quill opens your journal and the seal prepares a correction. Use the scales for experiments, the hourglass for playback, the record for music and the loose page for the day’s letter. **My atlas** below the picture keeps your reading routes.

画里十件物品和下方文字索引一一对应。地球仪进年鉴，望远镜回星盘，书架通往藏书阁。手稿看足迹，羽毛笔写手记，蜡封准备纠错。天平做实验，沙漏按年播放，唱片听音乐，信笺读当天的来信。图下「私人星图」可编排、保存和分享航线。

**Project history · 项目历史**　In the Almanac, switch between **Two chronologies** and **Editions** to keep the selected entry and revision in one window. A catalogue date records this project’s history. It cannot establish the first upstream formalization date.

在年鉴打开「项目历史」，切换「双重纪年」和「星图版次」时会保留各自的选择。收录记录只反映本项目的历史，不能判定上游最初完成形式化的时间。

**Nocturne · 夜曲**　Select the record to open [The Macarons Project’s official video](https://www.youtube.com/watch?v=Ev_-gOW-gMo) in a separate player tab. Return to the atlas to explore. Select the record again to reach the playback controls. Background playback depends on your browser.

点黑胶唱片，在独立标签页打开 YouTube 官方播放器。切回星图，唱片随播放缓缓转动。再点唱片可回到播放器暂停或重播。后台播放取决于浏览器和设备。

**Snapshots · 快照**　`scripts/export_sky.py` also writes `collections.json`, `concepts.json`, `formalchem.gz` and `explain.json`. After a Lean build, run `python3.11 scripts/export_interior.py` to refresh `site/interior.gz`. Run `python3.11 scripts/export_editions.py` in a checkout with full Git history to refresh `site/editions.json`. The edition archive preserves pre-squash records and lists previous catalogue states. The current state lives in `sky.json` so a commit never has to include its own ID. The static build copies these two snapshots and the recorded goals in `anatomia.json`. The lightweight check compares proposition IDs, declaration targets and snapshot structure. A proof dependency can change without changing its ID or target, so regenerate the snapshot after proof changes.

更新证明后先完成 Lean 构建，再生成证明引用快照。版次快照需要完整 Git 历史。静态站点构建复制这两份文件和记录证明目标的 `anatomia.json`。 轻量检查会核对目录命题编号、声明目标和快照结构。若证明引用发生变化而命题编号与目标未变，仍须重新生成快照才能发现。

<a id="reading-the-chart"></a>
## Reading the chart · 阅读星图

星图上的射线、实心圆、点环和方框依次表示本库证明（含封装）、上游证明、部分覆盖或仅陈述或存疑、待形式化。打开手稿核对确切状态。方向跨越多个学科时，星图上只出现一次。

See [scale and zoom conventions](../docs/design/visual-design-system.md#interactive-sky) for sector widths, label thresholds and the source reader.

- Chemistry, Physics and Materials science share one sky. Directions with two fields straddle their common boundary. Those with three sit near the pole. Each direction appears once on the map and in every relevant menu.
- The map and legend share one glyph renderer. Rays mark local proofs including wrappers, a disc marks upstream proofs, a dotted ring marks partial results, statements or disputed entries, and a square marks open work. The folio gives the exact status.
- Constellation lines are a minimum spanning tree over star positions, drawn only as the figure;
  catalogue dependencies appear as dashed lines when a star is selected.
- Uncharted directions are dotted outlines.


[路线图](../ROADMAP.md)提供统一的方向编号和双语主题；其他方向默认使用路线图阶段对应的领域。编辑时保留表格分隔符。主题选择显示所属方向中的双语术语，计数以父目录为准，交叉列出不增加星点。

The [roadmap](../ROADMAP.md) supplies the shared direction numbers and bilingual topics. The exporter defaults to the field of the roadmap phase for other directions. Keep the table separators intact when editing. Topic selection shows the bilingual term within its parent direction. Counts refer to the parent catalogue. Cross-listing never adds stars.


<a id="viewing-the-plate"></a>
## Viewing the plate · 观看图版

Drag the graduated rim to rotate the sky. Drag inside to pan, scroll or pinch to zoom, and choose Whole sky to restore the original orientation and scale.

沿刻度外圈拖动旋转星盘，拖动盘内平移，滚轮或双指缩放。点击「全图」恢复初始朝向与比例。

Use ✧ beside the zoom controls to hide the navigation. Escape or ↩ returns to the same mode and year. The quote timer runs only while this view is visible and motion is enabled.

点 ✧ 收起导航，按 Escape 或点 ↩ 回到原观察模式和年份。仅在页面可见、处于静观模式且未开启减少动态效果时轮换引文。
At close range, stars display catalogue IDs. Select one to highlight its catalogue neighbours.
Pale blue dashes lead from prerequisites to the selected star. Gold dashes lead to theories that build on it. Follow a link in the reading panel and use the back button to retrace your path. Previous and next follow catalogue order within the constellation.

浅蓝虚线从前置理论汇入选中的星，金色虚线通往以它为基础的理论。点开详情中的链接可以沿分支阅读，返回键沿原路回溯。上一颗和下一颗按同一星座内的目录顺序切换。

Each of the 55 directions has its own engraved figure in [plates.js](js/plates.js). The brass compass and faint plates help orient the reader. Use Ⅱ to pause rotation. The background in `assets/nebula.webp` and the dust lane in `assets/galactic-dust.webp` are decorative.

55 个方向各自在 [plates.js](js/plates.js) 中有一幅雕版图。黄铜指南针与淡色图版辅助定位，Ⅱ 可暂停旋转。`assets/nebula.webp` 背景和 `assets/galactic-dust.webp` 尘埃带仅作装饰。


## The folio and the compass · 手稿与指南针

Select a star to open the vellum leaf. Cover closes the book, and pressing the leather cover opens it again. The ribbon saves a favorite. On small screens ⤢ expands the sheet. QM-02 and QM-04 have detailed MathML plates and source excerpts. The remaining selected results use the concordance above. The formula and gloss are editorial. Opening the excerpt reads the exported declaration line from the local text or the pinned FormalChem archive. Recheck the gloss when the theorem changes.

点星翻阅手稿，按「封面」合书，再点皮面开卷。红色书签可收藏，手机上按 ⤢ 展开书页。QM-02、QM-04 两页附有精排公式与证明节选，其他选读命题由上方对照表提供。展开节选时，阅读器从导出的声明行开始读取源码。公式与注释由人工编写，定理更新后须复核。

The branch key reflects the relations recorded for each theory. Expand one neighbour with + or a whole layer with the toolbar. In the compass, choose **Paths**, select the two endpoints and press **Show shortest route**. The map displays the steps directly. Paths can traverse recorded relations in either direction and need not be proof chains. Favorites and reading history stay in browser local storage. The personal constellation connects stars in the order saved.

书页列出目录已有的关系。按「＋」可展开一颗关联星，也可整层展开。在指南针的「寻径」中选好起点、终点，点「在星图显示最短航线」即可逐站阅读。寻径沿目录关系双向搜索，路径不保证是推导链。收藏和阅读记录保存在浏览器本地，个人星座按收藏顺序连线。按 Ⅱ 暂停自转，✧ 隐藏导航。星盘遵循系统的减少动态效果设置。

Pinyon Script and Ma Shan Zheng are bundled from Fontsource under the licenses in [fonts](fonts/). The leather and vellum textures are decorative.

Pinyon Script 与马善政字体由 Fontsource 提供，许可见 [fonts](fonts/)。皮革和羊皮纸纹理仅作装饰。

Choose **Open book** for a spread. Use the arrow keys or swipe across the page to move between entries. Narrow screens switch between **Text** and **Sources & links**. Escape closes the spread. In the compass, visit an unread star, browse unformalized entries, display a shortest route on the map or download the 2400 × 2600 commemorative PNG.

点「全屏阅读」展开对页，用左右方向键或横滑翻阅相邻条目。窄屏切换「正文」与「资料与关系」，Escape 收起书页。在指南针里可随机造访未读之星、浏览待形式化条目、将最短航线画回星图，或下载 2400 × 2600 的纪念星图 PNG。

### Reading Lean · 阅读源码

Try `QM-04`. Open a complete local file, jump by declaration or line number, inspect explicit types where available, and download the `.lean` file. Matching annotations pair a formula with the source. Vendored files include access to the pinned original and attribution. External-only links open upstream. The reader matches source text and does not run Lean.

试读 `QM-04`。打开本地完整文件，按声明或行号跳转，查看可识别的显式类型，下载 `.lean`。有对应批注时可对照公式。已纳入仓库的第三方文件可核对固定版本的上游原文和署名，只有外链的来源则直接前往上游。阅读器按文本定位，不运行 Lean。

## Browser data contract · 前端数据契约

Historical editions retain the optional `coverage` map by theory ID so an extension can reach full coverage without changing its provenance.

历史版次保留按理论编号索引的可选 `coverage` 映射，使拓展可以达到完整覆盖而不改变来源归属。

For `imported-improved`, `coverage` is `partial` or `full`. The proof filter **✦ Imported & extended** includes both. The folio resolves each ID in `extensions` against its owning local proposition, retaining its source line, credit and review flag. See [provenance](../docs/provenance.md#extensions).

在证明筛选器中选「✦ 引入并拓展」，可查阅 Atlas 对已有证明补充的结论。部分覆盖的条目也可从「部分覆盖」找到。手稿中「Atlas 补证」的编号直接链接到本库源码，原有命题仍指向原库。

Optional `propositions[]` maps stable child IDs to names and Lean declarations. Local declarations open in the source reader. Imported declarations link to pinned upstream source. Optional `reviewed` records an independent statement review, and `depends` links other active proposition IDs. Missing review means pending. The theory graph remains separate. A child with `kind="statement"` is a Prop definition without a proof. Other indexed declarations are theorems or lemmas. See the [audit procedure](../docs/proposition-candidates/).

可选的 `propositions[]` 将稳定子编号映射到名称和 Lean 声明。本库声明在站内阅读器打开，上游声明链接到固定版本的上游源码。可选的 `reviewed` 独立记录命题审核，`depends` 连接其他有效命题编号。没有审核记录表示待审核。理论关系图仍独立保留。标有 `kind="statement"` 的子命题仅定义了 Prop，不含证明。其余编号对应定理或引理。详见[核验流程](../docs/proposition-candidates/)。

Export `sky.json` and `formalchem.gz` together. Only a vendored excerpt or source page requests the archive. A revision mismatch stops the reader. The map reads the following fields.

星表和归档须来自同一次导出。展开第三方证明节选或打开相应源码页时才读取归档，版本不匹配时停止展示。下表仅列出前端消费的字段。

| Record | Fields and meaning |
|---|---|
| `directions[]` | `n`, `en`, `zh`, `scope`, `charted`, nullable `namespace`, bilingual `topics[]` and `fields[]` with one or more of `Chemistry`, `Physics`, `Materials`. Sector geometry lives in [atlas.js](js/atlas.js). New three-field directions get a deterministic position near the centre. 方向记录：编号、中英名称、范围、绘制标志、可空命名空间、双语主题与一个或多个领域。扇区几何由 atlas.js 管理，新三领域方向在中心附近确定性定位。 |
| `theories[].references[]` | `key`, formatted `citation` and `roles[]` with `role`, `locator`, `scope` and optional `propositions`. Empty roles mean unclassified. [Schema · 七类文献关联](../literature/README.md). 文献记录含键、格式化引文、角色与定位和范围，可选命题编号；空角色表示未分类。 |
| `collections.json → papers[].roles` | Maps theory IDs to the same role arrays. Missing IDs are unclassified. The bibliography filters by the selected theory’s role. 文献角色按理论编号区分，保留旧版 `ref` 和最早引用年份。 按理论编号映射同一角色数组，缺失编号未分类；书目按所选理论角色筛选。 |
| `theories[]` | `id`, `name`, `dir` (direction number), `setting`, `status`, nullable `note`, `who`, `year` and formatted bibliography `ref`. `referenceYear` is the earliest cited publication year or null. The draft `year` never substitutes for it. 理论含编号、名称、方向、设定、状态、可空注释、署名、年份与格式化书目。referenceYear 是最早所引出版年或 null，草拟 year 不替代它。 |
| Pending upstream ports | `port-pending` → 源码已移植，待核验。Each `sources[]` record carries a pinned upstream URL, `declaration` and `state: "port-pending"`. These records are excluded from admitted imports and proof coverage. 待核验上游移植：来源记录带固定上游链接、声明及 port-pending 状态，不计入已准入导入或证明覆盖。 |
| Draft and partial evidence | `proof-written` exports local drafts in `sources[]` with verification pending. `proved-partial` links via `crosslist[]` to numbered results on their owning entries. Partial entries can also carry drafts. A source marked `draft: true` always awaits verification, even alongside an admitted result. Neither status counts as full coverage. 草稿与部分证据：proof-written 导出待核验本地草稿，proved-partial 通过 crosslist 链接归属条目的编号结果。部分条目也可附草稿；draft: true 始终待核验，即使旁有已准入结果。两种状态均不算完整覆盖。 |
| Coverage and credit | `status` selects the shared label and glyph in [atlas.js](js/atlas.js). Local proofs carry `by` and optional `contribution`. Imported sources and propositions carry optional `fixed_by` for the exact file. `unknown` indicates a recorded edit with no confirmed model. File identity is separate. 覆盖与署名：status 控制共同标签和图形；本库证明记录 by 和可选 contribution。导入来源与命题可按精确文件记录 fixed_by；unknown 表示修复者未确认，文件一致性另记。 |
| Reading notes | Optional `explained` indicates an available explanation. Optional `conceptIds[]` lists linked concepts. Both datasets load on expansion. 阅读旁注：可选 explained 指示可用讲解，conceptIds 列关联概念，两者展开时加载。 |
| Catalogue graph | `depends[]`, optional `generalizes[]`, `approximates[]`, `equivalent[]`. These are curated theory IDs. See [graph.py](../scripts/graph.py) for direction and meaning. The interactive map has no separate graph file. 目录关系为人工编纂理论编号，方向与含义见 graph.py，交互星图没有单独图文件。 |
| Sources | `from` is nullable or a list of `library:entry` or `library:entry#theorem` strings. Use `sources[]` for display and navigation. `name` omits the theorem suffix. Use the exported one-based `line` and pinned `url` including its anchor when supplied. 来源 from 可空或为 library:entry / library:entry#theorem 列表；展示和导航用 sources，name 去除定理后缀。使用导出的一基行号和含锚点的固定 url。 |
| `sources[]` | Local modules carry `name`, `text` and `line`. Upstream entries carry `name`, `url` and `state`. A vendored file or directory also supplies `path`, `count` and an optional declaration `line`. Without a local copy, follow the upstream link. 本库模块含名称、文本和行号；上游含名称、链接与状态。第三方本地文件或目录另含路径、数量和可选声明行号，无本地副本时前往上游。 |

For example, `QM-04` may have a theorem suffix in `from`; its display name omits it. The reader uses `sources[].line`, and original links retain `sources[].url`. Local authorship, contribution type and file comparison use `by`, `contribution` and `sources[].state` respectively. Imported-file fix credit comes from `sources[].fixed_by` or `propositions[].fixed_by`. See [provenance](../docs/provenance.md).

例如 `QM-04` 的 `from` 可以带有 `#定理名`，展示名称不带后缀。站内阅读器直接使用 `sources[].line` 定位，原文链接沿用 `sources[].url`。本库作者、贡献类型和文件比对结果分别取自 `by`、`contribution` 和 `sources[].state`。导入文件的修正署名取自 `sources[].fixed_by` 或 `propositions[].fixed_by`。详见[来源说明](../docs/provenance.md)。

For a standalone node-link export, run `python3 scripts/graph.py export OUT` with a path of your choice.

若需独立的节点—边导出，在 `python3 scripts/graph.py export OUT` 中指定输出路径即可。

## Browser assets · 浏览器资源

The AI-illustrated gallery (`assets/bibliotheca-hall.webp`) and study (`assets/observatory.webp`) use different coordinate systems. Check object positions and the equivalent text controls after any art change. 藏书阁和私人书房使用 AI 绘制的插画，替换后须分别复查画中落点和文字入口。

The browser and [static builder](../scripts/build_pages.sh) use the same WebP images. The two leaf corners in `ivy.css` are embedded assets. Both HTML pages embed a 64 px WebP favicon from the crescent.

浏览器与[静态构建器](../scripts/build_pages.sh)使用相同的 WebP 图片。`ivy.css` 中的两枚叶角为内嵌资源；两个 HTML 页面均内嵌由弦月图案制成的 64 px WebP 站点图标。

The bundled Ma Shan Zheng font is a subset. When introducing new Chinese characters, regenerate from the **full** licensed font using FontTools with Brotli support. Run from the repository root and keep the [licence](fonts/ma-shan-zheng-LICENSE.txt) alongside the subset.

新增中文文案后，从完整的马善政字体重新生成子集。下列命令中的输入路径应指向原始字体，现有子集无法补入缺字。未收录的字符由系统字体回退显示。

```bash
cat site/*.html site/css/*.css site/js/*.js site/sky.json > /tmp/atlas-characters.txt
pyftsubset /path/to/full/ma-shan-zheng.woff2 --text-file=/tmp/atlas-characters.txt \
  --flavor=woff2 --output-file=site/fonts/ma-shan-zheng.woff2
```

## Optional static build · 可选的静态打包

### Optional hosting on AI4QC · 可选的 AI4QC 托管方式

The site is available at `atlas-coelestis.stream`, including the experimental [WebXR preview](https://atlas-coelestis.stream/xr-preview?lang=en). The AI4QC path below remains an alternative deployment approach.

网站已通过 `atlas-coelestis.stream` 提供服务，包括实验性的 [WebXR 预览](https://atlas-coelestis.stream/xr-preview?lang=zh)。下文的 AI4QC 路径保留为另一种部署方式。

If hosted on AI4QC, the project would be served at `https://ai4qc.github.io/atlas-coelestis/`. AI4QC’s existing site publishes its entire `build/` directory after `make freeze`. Include the complete atlas bundle as `build/atlas-coelestis/` in that build, keeping the main homepage intact. A separate Pages deployment to the same domain would replace the main site.

若由 AI4QC 主站托管，访问路径为 `/atlas-coelestis/`。本地可运行 `bash scripts/build_pages.sh build/atlas-coelestis`，再用 `python3 -m http.server 8732 --directory build` 测试该子路径。正式发布时需由主站每次构建都包含这个子目录，可参考主站已有的 PARC 目录复制步骤。静态包包含公开可读的星表、声明节选与源码归档，发布前请核对公开范围。

Run `bash scripts/build_pages.sh` to create a local WebP bundle in a fresh `build/pages/` directory. To rebuild, pass a new output path. This command does not publish the site.

运行 `bash scripts/build_pages.sh`，会在尚不存在的 `build/pages/` 生成 WebP 静态包。再次打包可传入新的输出路径。此命令只在本地生成文件。

[Complete user manual · 完整用户手册](../docs/guides/user-manual.md) · [中文用户手册](../docs/guides/user-manual.zh-CN.md) · [Visual design system · 视觉设计规范](../docs/design/visual-design-system.md) · [Proof provenance · 证明来源](../docs/provenance.md)

The lightweight CI regenerates and checks the catalogue-derived assets. The optional manually triggered full-build job also regenerates proof and history snapshots; it needs built Lean modules and full Git history. Update these snapshots when their inputs change. The history snapshot reflects committed catalogue revisions and cannot include uncommitted edits.

轻量 CI 检查目录生成的数据。手动选择的完整构建还会重新生成证明与历史快照，需要已构建的 Lean 模块和完整 Git 历史。历史快照记录已提交的目录版本，不包含未提交修改。

### Reading notes · 旁注与概念

Folio notes load on demand. Optional `explained` points to a theory in `explain.json`. Its independent `reviewed` field controls the draft warning. Optional `conceptIds` points to records in `concepts.json`. Edit `concepts/*.toml` to add a stable ID, bilingual names and definitions, optional symbol, unit and independent `reviewed` record, and explicit `theories` and `propositions` links. A proposition also makes the concept visible on its parent folio.

手稿的「旁注与概念」按需读取讲解和概念。讲解和概念分别有独立的审核记录，未审核时显示草稿提示。概念可通过理论或子命题编号关联到手稿，关联不产生前置关系。

<a id="proof-snapshot"></a>

### Proof snapshot · 证明快照

In `interior.gz`, `propositionRoots` maps numbered propositions to Lean declarations. The viewer checks the parent and declaration name before opening a root. Reverse references count only direct uses by numbered roots in this snapshot. Definitions are not expanded, so the graph is not a complete dependency or axiom closure. After catalogue proposition changes, build the relevant Lean sources and run `python3.11 scripts/export_interior.py`, then include the updated snapshot in the change. The lightweight CI checks that its proposition roots match the catalogue.

增删或修改目录中的命题后，先构建相关 Lean 模块，再运行 `python3.11 scripts/export_interior.py` 并一同更新快照，轻量 CI 会检查快照与目录是否一致。定义不会展开，图谱不能用于判断完整依赖或公理闭包。

**Find references** locates Lean declarations by proposition ID. It counts only direct uses by numbered proofs in the snapshot, which may be truncated. An empty list does not establish that a result is unused. Editorial prerequisites are maintained separately.

「查引用」按子编号定位 Lean 声明。只统计快照中已编号证明的直接引用，可能有截断。空列表不表示无人使用。编辑标注的前置关系与这些证明引用分开维护。


The README counts distinct numbered Lean names and directed references between those names. The snapshot also includes unnumbered lemmas and axioms reached within two steps of a selected root. These extra nodes do not enter the README count.

README 统计已编号声明的不同 Lean 名称及其间的有向直接引用。快照还收录从选定声明出发两步内遇到的未编号引理和公理，这些节点不计入上述数字。

After refreshing the snapshot, run these checks from the repository root. 更新快照后，在仓库根目录刷新统计并检查编号映射。

```bash
python3.11 scripts/readme_progress.py
python3.11 -m unittest discover -s tests -p 'test_interior.py'
python3.11 -m unittest discover -s tests -p 'test_concepts.py'
```

The static site keeps browser scripts in `js/`, styles in `css/`, artwork in `assets/` and fonts in `fonts/`. HTML entry points and exported datasets remain at the site root.

网站脚本、样式、插画与字体分别存放在 `js/`、`css/`、`assets/` 和 `fonts/`。HTML 入口与导出的数据仍位于站点根目录。

<a id="linux-sandbox-verified"></a>
### Linux Sandbox Verified · Linux 沙箱核验

The manuscript and Lean reader show proof credit, machine verification and human
scientific review separately. An optional `theories[].sandbox` in `sky.json` identifies
the frozen input bundle, toolchain, UTC check time and exact declarations. An
unmatched entry has no badge. An individual proposition needs an exact local
Lean name match. Neither an author's name nor a successful machine check
establishes human scientific review.

Use `python3 scripts/sandbox_receipts.py <accepted-receipt.json> ...` to update
`catalog/verification/linux.json`, then regenerate the site. See [receipt provenance](../docs/provenance.md#linux-sandbox-receipts).
The exporter checks the direct statement, proof, build configuration and declaration
list before displaying a result. The badge explicitly identifies the historical
bundle because transitive dependencies may differ across revisions. Keep raw
receipts, job paths and private logs outside the website.

手稿与 Lean 阅读器分别显示证明署名、机器核验和人工科学审核。`sky.json` 的可选 `theories[].sandbox` 标识冻结输入包、工具链、UTC 核验时间及精确声明。未匹配的条目不显示徽章；单条命题须与本地 Lean 完整名称精确匹配。作者姓名和机器核验通过都不表示已经完成人工科学审核。

使用 `python3 scripts/sandbox_receipts.py <accepted-receipt.json> ...` 更新 `catalog/verification/linux.json`，再重新生成站点，详见[回执来源](../docs/provenance.md#linux-sandbox-receipts)。导出器在展示结果前核对直接陈述、证明、构建配置与声明清单。徽章明确标识历史输入包，因为不同版本的传递依赖可能变化。原始回执、任务路径与私人日志应保留在网站之外。

### Browser smoke test

The CI browser smoke test starts `scripts/serve_site.py`, opens the English star-map URL in a preinstalled Chromium-family browser, checks the cold DOM, and fails on browser-reported resource or JavaScript errors. It does not download a browser. To run it locally, set `BROWSER_BIN` when the executable is not on `PATH`:

```bash
BROWSER_BIN=/path/to/chromium node tests/frontend/test_browser_smoke.cjs
```

On runners without a Chromium-family executable the check prints an explicit skip message and exits successfully. A runner image that supplies Chromium can therefore enforce the smoke check without adding a project dependency.
