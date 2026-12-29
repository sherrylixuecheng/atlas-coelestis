# The interactive sky · 交互星图

[中文](#zh) · [English](#en)

<a id="en"></a>

The checked-in star map is ready to browse without running Lean. From the repository root, start the loopback server and open [the English chart](http://127.0.0.1:8731/?lang=en):

```bash
python3 scripts/serve_site.py --port 8731
```

Always use the same host (`127.0.0.1` rather than mixing `localhost`) so browser `localStorage` keeps your journal and favorites under one origin. To refresh site data after a catalogue edit, run `python3 scripts/export_sky.py` first. If startup reports an undefined global such as `Atlas`, inspect the first failed script in the browser's Network panel.

**Direct URL parameters**:
- `star` accepts a theory ID (`SS-01`), a numbered proposition (`QM-02.2`), or a unique catalogued Lean declaration name (e.g., [open the library at SS-01](http://127.0.0.1:8731/?lang=en&space=library&star=SS-01)).
- `space` opens `observatory`, `atlas`, `almanac`, `library` or `study` (omit to stay on the chart).
- `lang` selects `en` or `zh`, and `guide=1` replays the four-step onboarding tour. URLs never carry private local notes.

<a id="guide"></a>
## Quick lookup: what does each view do?

On a first visit, **A first reading** (`?lang=en&guide=1`, or **? → Start the SS-01 guide**) walks through search, the folio, highlighting λ in **Formula & Lean**, and opening the full Lean source; see the [illustrated tasks](../docs/guides/user-manual.md#task-1). Hover or press Tab to read control glosses (Escape dismisses a gloss; **?** opens the contextual tool index, and on touchscreens tapping **?** first lets you read an object's description before opening it).

| I want to… | Where to look | How to read it |
|---|---|---|
| Find a theory or theorem | Chart search | Enter `SS-01`, `SS-01.2`, a title, author or Lean declaration name. |
| Find an instrument | Crescent → Observatory | Search tool names or descriptions in English or Chinese (earlier tool names still resolve; see [familiar tools](../docs/design/experience.md#finding-a-familiar-tool)). |
| Compare two entries | Gemini → Genealogy | **Gemini** compares two folios and direct prerequisites side by side; **Genealogy** traces deeper common prerequisites and checks shared Lean proof references separately. |
| Distinguish edge types | Ripples of thought vs. Within a proof | **Ripples** follows curated `depends` links; **Within a proof** follows compiled Lean proof-term references (`interior.gz`). Constellation outlines are purely visual orientation. |
| Find unfinished work | Terra Incognita / Open ground | Rank open entries by unfinished descendants (total and direct) or inspect prerequisite coverage and isolates. |
| Compare chronology and logic | Almanac → Project history | **Almanac** orders entries by earliest cited publication year (`referenceYear`); **Project history** compares publication years with Atlas catalogue revisions (**Editions**). |
| Practise or study actively | Selected folios & Study | **Read / Explore / Reconstruct**, **The limits of assumptions**, **Uncharted stars**, and downloadable `.lean` exercises use prewritten hints; the site runs neither Lean nor live AI. |
| Back up or export notes | Study → quill → Scholar's Satchel | Notes live in browser `localStorage`; back up JSON or export selective archives via [Scholar's Satchel](../docs/guides/user-manual.md#scholars-satchel-export-format). |

## Knowledge graph, 3D sky and WebXR views

### Five knowledge-graph views (`graph.html`)

Accessible from the chart's lower-right **Graph** button, the Observatory, or any folio header (`sky.json` + on-demand `interior.gz`, zero backend server; see [analysis and evidence boundaries](../docs/knowledge-graph.md)):

- **[Overview](graph.html?view=global)** — Retains all theories (including isolates on the periphery) and collapses the four catalogue relation types into an undirected simple graph for greedy modularity clustering and two-level force layout (each cluster named after its highest-degree hub). Distances are illustrative; direction labels and the optional cross-theory Lean-reference overlay do not alter node positions. Select a cluster to zoom in, switch to the subject index to highlight one direction across clusters, or click a selected star twice to open its local neighbourhood.
- **[Science](graph.html?view=science&star=MB-07.2)** — Two-hop curated neighbourhood: directed arrows point from an entry to its prerequisite, generalized special case or approximated theory (`equivalent` is undirected); the sidebar retains neighbours beyond the drawing cap.
- **[Scientific premises](graph.html?view=science&star=PS-57.2)** — Displays bilingual premise sources, model scope and pending conditions from `js/kg-premises.js` for selected propositions (editorial notes awaiting expert review; excluded from layout and dependency counts).
- **[Lean proofs](graph.html?view=lean&star=MB-07.2)** — Places direct compiled callers on the left and referenced declarations on the right (starting from a theory's first exact numbered root), with pagination and explicit labels for missing or truncated roots.
- **[Compare](graph.html?view=dual&star=CE-06.6)** — Dual-layer view contrasting curated theory relations (top) against direct numbered Lean references (bottom), with gold dashed ownership lines and neighbourhood counts separated into same-order, reverse-only and unlinked pairs.

### Proposition orbits, desktop 3D (`spatial-3d.html`) and WebXR (`xr-preview.html`)

- **Proposition orbits**: Open [AN-02](http://127.0.0.1:8731/?star=AN-02&lang=en) → **Planetary system**. Blue planets show explicit proposition-level `depends`; gold companions show worked editorial special cases ([triage rules](../docs/proposition-candidates/README.md#special-cases); verify `js/cosmos.js` anchors via `python3 -m unittest discover -s tests -p test_orbit_sources.py` after upstream bumps).
- **3D & Knowledge Universe**: Click **3D** beside the 2D zoom controls to open [desktop 3D](spatial-3d.html?lang=en&layout=universe), which links onward to [seated WebXR](xr-preview.html?lang=en&layout=universe) (requires HTTPS or loopback and immersive WebXR; physical headset validation is still pending). Both share a 360° star field, community hubs (`layout=universe`), **Between the Stars** ([AN-02.2](spatial-3d.html?lang=en&star=AN-02.2), **Proofs & paths**, **Time sky**), and the three Observatory rooms (WASD + Q/E on desktop; seated gaze-turn in VR; see [scene contract](../docs/design/experience.md#theatrum-coeleste)). 2D annotations and 3D room notes live in separate Web-Locked `localStorage` keys and can be compared in the 2D journal. Chinese UI titles in [`js/spatial-titles.js`](js/spatial-titles.js) are navigation glosses only, not review records.

## Observing modes, Observatory spaces and desk instruments

### Observing modes on the 2D chart

- **Atlas** — Rotate the graduated rim, drag inside to pan, scroll/pinch to zoom, **Whole sky** to reset, `Ⅱ` to pause rotation, `✧` to hide chrome. Charted vs. Organic layouts and Nocturne/Aurora/Vesper/Charta palettes change appearance only.
- **Genesis** — Trace prerequisites layer by layer (e.g. from `QM-05` back to `QM-01`; arrows point toward dependents).
- **Chronos & The Celestial Almanac** — Filter or play through earliest cited publication years (`referenceYear`; undated entries sit separately at the end). In **Theory families**, blue light flows from direct prerequisites and gold light toward direct dependents; because foundational textbooks often postdate early applications, logical light can flow upstream against publication date.
- **Veritas** — Filter by proof coverage (**All**, **All with proofs incl. partial**, **✦ Imported & extended**, etc.).

### Four Observatory spaces

1. **The Celestial Atlas** — Sky chart, **Ripples of thought**, **Gemini / Genealogy**, **Terra Incognita**, **Uranometria** (55 engraved plates in [`js/plates.js`](js/plates.js)), and **Guided voyages** (five bilingual itineraries).
2. **The Celestial Almanac** — Chronological river, **Play by year**, and **Project history** (**Two chronologies** & **Editions** SVG export).
3. **[Bibliotheca](http://127.0.0.1:8731/?lang=en&space=library)** — Illustrated gallery leading to shelves (Bibliography & seven citation roles), open folio (Lean proof room & source reader), moonlit window (open ground) and armillary sphere (laboratory).
4. **[The Study](http://127.0.0.1:8731/?lang=en&space=study)** — Ten illustrated desk objects paired with an accessible text list (globe → Almanac, telescope → chart, shelves → Bibliotheca, manuscript → recent trail, quill → private research journal, seal → correction template, scales → Experimentum, hourglass → year playback, record → Nocturne audio tab, loose page → daily letter) plus **My atlas** route builder below.

<a id="at-the-desk"></a>
### Desk and proof-room instruments

| Instrument | Purpose |
|---|---|
| **Experimentum & Quid Si** | Sixteen interactive numerical models; switching to **Quid Si** lifts one hypothesis at the same slider settings to illustrate where a bound fails (illustrative numerics, not Lean execution). |
| **Formula & Lean** | Highlights symbol-to-Lean correspondences for selected `proved` and `imported` entries (`QM-02` and `QM-04` use detailed MathML in `folio.js`/`research.js`; others use `concordance.js`, `excerpts.js` and `notation.js`). |
| **Metamorphosis & Variorum** | Traverses `depends`, `generalizes`, `approximates` and `equivalent`, comparing multi-source formulations. |
| **Within a proof & Fundamenta** | Explores up to two hops of compiled theorem/axiom references (`interior.gz`), or reverse-searches foundational lemmas such as `mul_one`. |
| **Anatomia** | Replays 15 proofs (45 top-level steps across 13 entries, e.g. `TH-09`, `MD-01`, `SS-01`) from pre-recorded `trace_state` goals in `site/anatomia.json` (`python3 scripts/export_anatomia.py`). |

<a id="reading-the-chart"></a>
<a id="viewing-the-plate"></a>
## Glyphs, folio controls and reading notes

- **Glyph encoding** (shared by chart and legend; see [visual design system](../docs/design/visual-design-system.md#interactive-sky)): **rays** = local proof (including wrappers), **solid disc** = upstream proof, **dotted ring** = partial coverage, statement-only or disputed entry, **square** = open `todo` work. Two-field directions straddle sector boundaries; three-field directions sit near the central pole; cross-listing never duplicates stars ([roadmap](../ROADMAP.md)).
- **Folio & spread**: Select a star to open its vellum folio (**Open book** for full spread, arrow keys or swipe to turn entries, ribbon to favorite, **Paths** in the compass for bidirectional shortest catalogue routes, or 2400 × 2600 PNG export).
- **Reading notes**: `explained` loads bilingual explanations from `explain.json` and `conceptIds` loads glossary entries from `concepts.json` (`concepts/*.toml`), each carrying its own `reviewed` status independently of the theorem.

## Browser data contract, snapshots and static build

### Data contract (`sky.json`, `sources.gz`, `formalchem.gz`, `collections.json`)

Publish `sky.json`, `sources.gz` and `formalchem.gz` from the same `python3 scripts/export_sky.py` run (`export_sky.py` also writes `collections.json`, `concepts.json` and `explain.json`). Local Lean source text is content-addressed by SHA-256 in on-demand `sources.gz`; FormalChem uses pinned `formalchem.gz` (legacy inline `text` snapshots remain supported).

| Record | Consumed fields and semantics |
|---|---|
| `directions[]` | `n`, `en`, `zh`, `scope`, `charted`, nullable `namespace`, bilingual `topics[]`, `fields[]` (`Chemistry`, `Physics`, `Materials`). |
| `theories[]` | `id`, `name`, `dir`, `setting`, `status`, optional `coverage`, `by`, `contribution`, nullable `note`, draft `who`/`year`, formatted `ref`, `referenceYear` (earliest cited publication year or `null`, never substituted by draft `year`), curated edges (`depends[]`, `generalizes[]`, `approximates[]`, `equivalent[]`), optional `crosslist[]`, `extensions[]`, `explained`, `conceptIds[]`, `sandbox`. |
| `theories[].references[]` & `collections.json` | `key`, formatted `citation`, and `roles[]` (`role`, `locator`, `scope`, optional `propositions[]`); mirrored under `papers[].roles` in `collections.json`. |
| `theories[].propositions[]` | Stable child `id`, `name`, `lean`, optional `name_zh`, `role` (`step` for a derivation step or `support` for formalization support), `kind="statement"` (unproved `Prop` definition), `depends[]`, `reviewed`, `fixed_by`. The manuscript groups tagged entries in expandable lists. Search opens the matching list. An absent role carries no scientific rating. |
| `theories[].propositions[].sourceIndex` | Zero-based position in the parent's `sources` for a local declaration. Defaults to 0. Use the selected file with the proposition's own `line`. Sources marked `component` are reachable through individual propositions and omitted from the main source list. |
| `theories[].sources[]` | Derived from `from` / local modules: local entries carry `name`, `sha256`, optional 1-based `line` (and `draft: true` for `proof-written` / unverified `draft_modules`); upstream entries carry `name` (without `#theorem`), pinned `url`, `state` (`unchanged`, `modified`, `external`, `port-pending`), optional `path`, `count`, `line`, `fixed_by`. |

<a id="proof-snapshot"></a>
### Snapshots (`interior.gz`, `editions.json`, `anatomia.json`)

After Lean proof or proposition changes, rebuild affected Lean modules and refresh snapshots from a full-history Git checkout:

```bash
python3 scripts/export_interior.py   # refreshes site/interior.gz (2-hop theorem/axiom references; definitions are not expanded)
python3 scripts/export_editions.py   # refreshes site/editions.json (past committed states; current state lives in sky.json)
python3 scripts/readme_progress.py
python3 -m unittest discover -s tests -p 'test_interior.py'
python3 -m unittest discover -s tests -p 'test_concepts.py'
```

<a id="linux-sandbox-verified"></a>
### Linux Sandbox Verified badge

`theories[].sandbox` displays the bundle hash, toolchain, UTC timestamp and declarations from `catalog/verification/linux.json`. Badges require an exact declaration match. Human review is recorded separately in `reviewed`. See [receipt import and site export](../docs/provenance.md#linux-sandbox-receipts).

### Fonts, assets, static bundle and smoke test

- **Assets & fonts**: Scripts live in `site/js/`, styles in `site/css/`, WebP artwork in `site/assets/` (verify interactive coordinates after any artwork update to `bibliotheca-hall.webp` or `observatory.webp`), and subsetted fonts (`Pinyon Script`, `Ma Shan Zheng`) with licences in `site/fonts/`. All six HTML entry pages embed a 64 px crescent WebP favicon. Regenerate the Chinese font subset from the **full** licensed font whenever new Chinese glyphs are introduced:
  ```bash
  cat site/*.html site/css/*.css site/js/*.js site/sky.json > /tmp/atlas-characters.txt
  pyftsubset /path/to/full/ma-shan-zheng.woff2 --text-file=/tmp/atlas-characters.txt \
    --flavor=woff2 --output-file=site/fonts/ma-shan-zheng.woff2
  ```
- **Static build & hosting**: Live at `atlas-coelestis.stream` (including `/xr-preview`). Run `bash scripts/build_pages.sh` to create a local bundle in a fresh `build/pages/` directory (or `bash scripts/build_pages.sh build/atlas-coelestis` for subpath hosting such as `ai4qc.github.io/atlas-coelestis/`).
- **Browser smoke test**:
  ```bash
  BROWSER_BIN=/path/to/chromium node tests/frontend/test_browser_smoke.cjs
  ```
  Starts `serve_site.py`, checks cold DOM rendering and fails on resource or JS console errors (skips cleanly when no Chromium binary is installed).

---

<a id="zh"></a>

## 中文说明：交互星图指南

仓库已附带浏览星图所需的全部静态数据，无需安装或运行 Lean。在仓库根目录启动本地回环服务后打开[中文星图](http://127.0.0.1:8731/?lang=zh)：

```bash
python3 scripts/serve_site.py --port 8731
```

请统一使用 `127.0.0.1`（避免与 `localhost` 混用），以免浏览器按不同源隔离 `localStorage` 中的手记与收藏。修改目录后如需刷新站点数据，请先运行 `python3 scripts/export_sky.py`。若页面报 `Atlas is not defined` 等错误，请先在浏览器网络面板排查最早加载失败的脚本。

**常用网址参数**：`star` 支持理论编号（`SS-01`）、子命题编号（`QM-02.2`）或唯一登记的 Lean 声明名（如[带着 SS-01 进入藏书阁](http://127.0.0.1:8731/?lang=zh&space=library&star=SS-01)）；`space` 可选 `observatory`、`atlas`、`almanac`、`library`、`study`；`lang` 可选 `zh` 或 `en`；`guide=1` 重播四步新手引导。分享链接不会携带任何本地私人手记。

### 快速导览：各视图与工具做什么？

首次访问可跟随「第一次读星」（`?lang=zh&guide=1` 或 **? → 开始 SS-01 引导**；详见[用户手册图解任务](../docs/guides/user-manual.zh-CN.md#task-1)）。鼠标悬停或按 Tab 可查看控件短注，按 Esc 关闭浮层，按 **?** 打开当前空间的工具索引（触屏设备请先点 **?** 再点插画物件以阅读说明）。

| 我想…… | 入口位置 | 读法与边界 |
|---|---|---|
| 查找理论或定理 | 星图搜索框 | 输入 `SS-01`、`SS-01.2`、中英文标题、作者或 Lean 声明名。 |
| 按功能找工具 | 弦月 → 观象台 | 支持中英文名称或简介搜索（旧版入口名仍兼容，见[入口对照](../docs/design/experience.zh-CN.md#finding-a-familiar-tool)）。 |
| 对比两条理论 | 双星对读 → 知识血缘 | 「双星对读」并排比较假设、来源与共同直接前置；「知识血缘」继续上溯并单独核对共享的 Lean 证明引用。 |
| 区分两种连线 | 理论涟漪 vs. 证明的内部星空 | 「理论涟漪」沿人工编纂的 `depends` 展开；「证明的内部星空」沿编译提取的 Lean 引用（`interior.gz`）展开。星座轮廓仅供视觉定位。 |
| 查找待补工作 | 知识疆界 / 未明之地 | 按未完成后续条目数（总计与直接）排序，或排查前置已就绪的缺口与孤点。 |
| 对照年代与项目修订 | 星河年鉴 → 项目历史 | 「星河年鉴」按最早所引文献出版年（`referenceYear`）排布；「项目历史」对照出版年与目录收录版次（支持导出 SVG）。 |
| 留白推演与练习 | 部分手稿 & 私人书房 | 「阅览 / 探寻 / 重构」、「假设的边界」、「暗星探索」及可下载的 `.lean` 练习均采用预写提示；网页不执行 Lean，也未接入实时 AI。 |
| 备份或精选导出手记 | 私人书房 → 羽毛笔 → 行囊 | 手记保存在本地浏览器 `localStorage`；清理缓存前请备份 JSON 或用[行囊](../docs/guides/user-manual.zh-CN.md#scholars-satchel-export-format)导出。 |

### 知识图谱、命题轨道与三维 / VR 空间视图

#### 五种知识图谱视图（`graph.html`）

可从星图右下角「图谱」、观象台或手稿页眉进入（直接读取 `sky.json` 并按需加载 `interior.gz`，无需后端服务；详见[知识图谱分析边界](../docs/knowledge-graph.zh-CN.md)）：

- **[全图 · Overview](graph.html?view=global)**：保留全部理论（孤点置于外围），将四类目录关系折叠为简单无向图做贪心模块度聚类与两级力导向布局（各星团以度数最高的核心条目命名）。距离仅作示意，方向标签与可选的跨理论 Lean 引用图层均不改变节点坐标。点击星团放大，切到学科索引可高亮散布在各团中的同方向理论，双击已选星点进入局部邻域。
- **[科学关系 · Science](graph.html?view=science&star=MB-07.2)**：展示两步邻域，有向箭头从条目指向其依赖、所推广的特例或所近似的理论（等价关系无向）；侧栏完整保留超出画布上限的邻居。
- **[科学前提 · Scientific premises](graph.html?view=science&star=PS-57.2)**：在局部侧栏展示 `js/kg-premises.js` 中为部分命题整理的双语前提来源、适用模型与待证条件（属待专家复核的编辑旁注，不参与布局与依赖统计）。
- **[Lean 证明 · Lean proofs](graph.html?view=lean&star=MB-07.2)**：左侧为直接调用方，右侧为被引用声明（选中理论时从首个精确匹配的编号命题出发），明确标注缺失或截断证据。
- **[双层对照 · Compare](graph.html?view=dual&star=CE-06.6)**：上层为目录科学关系，下层为已编号声明的直接编译引用（金色虚线仅表归属），按同向、仅反向与无目录连线分别统计局部邻域。

#### 命题轨道、桌面 3D（`spatial-3d.html`）与 WebXR（`xr-preview.html`）

- **命题轨道**：打开 [AN-02](http://127.0.0.1:8731/?star=AN-02&lang=zh) →「行星系」，蓝色行星仅展示显式子命题 `depends`，金色伴星展示编辑整理的具名特例（遵循[筛选规则](../docs/proposition-candidates/README.md#special-cases)；升级上游版本后运行 `python3 -m unittest discover -s tests -p test_orbit_sources.py` 校验 `js/cosmos.js` 锚点）。
- **三维星图与知识宇宙**：点击二维缩放控件旁的 **3D** 进入[桌面 3D](spatial-3d.html?lang=zh&layout=universe)，并可由此进入[坐姿 VR 预览](xr-preview.html?lang=zh&layout=universe)（需 HTTPS 或本机回环及沉浸式 WebXR，尚待真机头显验收）。两者共用 360° 星场、星团中心跳转（`layout=universe`）、「群星之间」（[AN-02.2](spatial-3d.html?lang=zh&star=AN-02.2)、「证明与路径」、「时光星图」）及观象台三间房（桌面支持 WASD 行走与 Q/E 转身；二维批注与三维手记分库加锁存储，可在二维研究手记中对读追加）。[`js/spatial-titles.js`](js/spatial-titles.js) 中的中文标题仅供界面导读，不代表人工科学审核。

### 观察模式、观象台四空间与案头工具

- **五种二维观察模式**：**星图**（外圈旋转、盘内平移、滚轮缩放、「全图」复位、`Ⅱ` 暂停、`✧` 隐去控件，支持星图/自然星云布局与四套配色）、**溯源（Genesis）**、**文献年代（Chronos）**、**星河年鉴**（「理论谱系」中蓝光自直接前置汇入、金光流向直接后续；因教材常晚于早期应用论文，逻辑光流可逆年代而上）、**证明（Veritas）**。
- **观象台四处空间**：**天穹星图**（含理论涟漪、双星对读/知识血缘、知识疆界、55 幅星座图鉴与五条星间旅程）、**星河年鉴**（按年播放与项目历史/版次对比）、**[藏书阁](http://127.0.0.1:8731/?lang=zh&space=library)**（书架文献星河、手稿 Lean 证明室、月窗待补缺口、浑天仪实验室）、**[私人书房](http://127.0.0.1:8731/?lang=zh&space=study)**（十件插画案头器物与文字清单一一对应，下方配「私人星图」航线编排）。
- **案头与证明室核心工具**：**数学实验室 & 假设的边界（Quid Si）**（16 个可调数值模型，同参数撤去假设观察失效边界）、**公式与 Lean**（符号级高亮联动，`QM-02`/`QM-04` 采用精排 MathML，其余由 `concordance.js` / `excerpts.js` / `notation.js` 驱动）、**理论变形与证明校勘**、**证明的内部星空与数学基石**、**证明解剖（Anatomia）**（基于 `site/anatomia.json` 回放 13 个方向 15 份证明的 45 个顶层步骤）。
- **星标图例**（详见[视觉设计规范](../docs/design/visual-design-system.zh-CN.md)）：**射线** = 本库证明（含封装），**实心圆** = 上游证明，**点环** = 部分覆盖 / 仅陈述 / 存疑，**方框** = 待形式化（`todo`）。双学科方向跨扇区边界，三学科共用方向环绕中心极点，交叉列出（`crosslist`）不重复增加星点。

### 前端数据契约、快照刷新与静态打包

- **同源导出契约**：`sky.json`、`sources.gz` 与 `formalchem.gz` 须由同一次 `python3 scripts/export_sky.py` 导出（同时生成 `collections.json`、`concepts.json`、`explain.json`）。本库 Lean 源码按 SHA-256 摘要存入按需加载的 `sources.gz`，FormalChem 源码存于固定版本的 `formalchem.gz`。
- **证明与版次快照刷新**：增删改命题或证明后，先编译对应 Lean 模块，再在拥有完整 Git 历史的工作区依次运行 `python3 scripts/export_interior.py`、`python3 scripts/export_editions.py`、`python3 scripts/readme_progress.py` 及 `test_interior.py` / `test_concepts.py` 测试（注意：`interior.gz` 不展开 `def` 定义，空引用列表不代表无人使用）。
- **Linux 沙箱核验徽章**：`theories[].sandbox` 读取 `catalog/verification/linux.json`（参见[来源说明](../docs/provenance.md#zh)），仅在声明精确匹配时显示历史输入包与工具链摘要，不代表通过专家科学审核（`reviewed`）。
- **字体子集、静态打包与冒烟测试**：六个 HTML 入口页均内嵌 64 px 弦月 WebP 图标；新增中文字符后须从**完整授权原版**马善政字体运行 `pyftsubset` 重新生成 `site/fonts/ma-shan-zheng.woff2`。运行 `bash scripts/build_pages.sh` 可在本地全新 `build/pages/` 目录生成静态发布包；设置 `BROWSER_BIN=/path/to/chromium node tests/frontend/test_browser_smoke.cjs` 可在本地运行与 CI 相同的无头浏览器冷启动与零控制台报错检查。
