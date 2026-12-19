# Public Lean inventory · 化学、物理、材料科学

按化学、物理、材料科学三个方向检索。同一仓库可以横跨多个方向，在总表只计一次。
量子计算属物理，涵盖量子线路、算法、纠错和量子信息。旧普查中的排除记录可重新评估。

Search chemistry, physics and materials science separately; a repository may span disciplines but is counted once overall. Quantum computing belongs to physics, including circuits, algorithms, error correction and quantum information. Exclusions in earlier surveys may be reassessed.

**先看本轮输出目录的 `physical.md` 或 `physical.csv`。** 这份复验清单来自
[物质科学选录](../../census/survey/physical-selection.csv)。每项都要有具体的科学对象、
Lean 声明、固定版本和适用范围。P0 优先复验，P1 后续核查，compare 先与已有理论比较。
宽检索的关键词命中仅供发现线索。正式引入另走[入库流程](ADMISSION.md)。

**Start with `physical.md` or `physical.csv` in the current output directory.** This revalidation list comes from the [physical-science selection](../../census/survey/physical-selection.csv). Each item needs a concrete scientific object, Lean declaration, pinned version and scope. Revalidate P0 first, check P1 subsequently, and compare entries marked compare with existing theories first. Broad keyword hits are discovery leads only. Formal imports follow the separate [admission workflow](ADMISSION.md).

The sweep is separate from the release monitor. It never imports a library or
changes a scientific record. Use Python 3.11+. Online runs require an authenticated GitHub CLI.
All GitHub queries are read-only. Only public records are retained. Never run
code from a search hit. Raw results stay in ignored `build/github-sweep/`.

普查与发行版监测器分开，不导入库或改变科学记录。使用 Python 3.11+；联网运行需已认证 GitHub CLI。所有 GitHub 查询只读，只保留公开记录，不运行检索命中的代码。原始结果放在被忽略的 `build/github-sweep/`。

<a id="repeatable-runs"></a>

## 周期复查 · Repeatable runs

以下是建议的维护节奏，尚未启用自动调度。按需要在仓库根目录选择一条命令。
首次在新环境运行全量普查，之后才能离线刷新。联网检索需已登录的 GitHub CLI。
这些命令都不会入库、运行 Lean 或修改证明快照。

The proposed cadence above is not scheduled. Choose a command from the repository root as needed. A fresh environment requires a full scan before offline refresh; online discovery needs an authenticated GitHub CLI. None of these commands admits results, runs Lean or changes proof snapshots.

| 时机 · When | 命令 · Command | 先看这里 · First output |
|---|---|---|
| 每周检查新发行版 · Weekly release check | `python3 scripts/survey/monitor.py` | `build/survey-monitor-latest.json` |
| 目录变动后离线刷新 · Offline after catalogue edits | `python3 scripts/survey/run.py --refresh` | `build/github-sweep/refreshed/changes.csv` |
| 每月全量普查 · Monthly discovery | `python3 scripts/survey/run.py --full` | `build/github-sweep/runs/YYYY-MM-DD/REPORT.md` |

`changes.csv` 对照上一轮成功的全量普查。先看 `field` 为 `atlas` 的状态变化，再看新仓库、
发行版、提交和许可。首次没有可比较的基线时，差异表只有表头。离线刷新不会改变基线。
每周的[增量检查](#release-monitor)独立保存状态，不能替代全量普查。

`changes.csv` compares against the preceding successful full scan: first inspect `field=atlas` status changes, then new repositories, releases, commits and licenses. Without a baseline, it contains headers only. Offline refresh does not alter the baseline. Weekly [incremental checks](#release-monitor) maintain independent state and do not replace full scans.

Disappearance from screening does not prove deletion.

条目从筛选中消失，不能证明仓库已删除。

- **Refresh** reads the most recent successful scan, falling back to the original
  local cache. It writes a separate report in `build/github-sweep/refreshed/`.
  It never contacts GitHub or advances the scan date. A fresh checkout needs
  a full scan first.

  **Refresh** 读取最近成功普查，无则回退原始本地缓存，另写 `build/github-sweep/refreshed/` 报告。不联网，不推进普查日期。新检出工作区须先全量检索。

- **Full** runs the language and README queries, REST reconciliation, source
  searches, metadata checks, screening and release-tree inspection. It then
  refreshes the curated shortlist and packages the results. Each UTC date
  has its own folder under `build/github-sweep/runs/`. Repeating the command
  resumes an incomplete day. Do not start overlapping scans. A successful
  run advances `runs/latest` only after the ZIP passes its integrity check.

  **Full** 执行语言和 README 查询、REST 对账、源码检索、元数据检查、筛选及发行版树检查，再刷新人工短名单并打包。每个 UTC 日期在 `build/github-sweep/runs/` 独立建目录；重跑恢复未完成当天任务，不要重叠启动。成功运行须在 ZIP 完整性检查通过后才推进 `runs/latest`。

## 检索边界 · Coverage limits

- The repository search excludes forks and searches archived repositories and
  projects without releases. It subdivides creation time down to seconds
  whenever a query reports over 950 hits, then follows cursors. Compare the
  reported and retrieved counts in each coverage file. GitHub's index changes
  during a run. The creation cutoff is not a historical snapshot.

  仓库检索排除 fork，包含归档及无发行版项目。查询报告超过 950 项时，将创建时间细分到秒，再翻页。逐覆盖文件比较报告数与取回数。GitHub 索引运行中变化，创建截止日期不是历史快照。

- Supplemental README queries look for “Lean 4” together with science terms.
  Code searches use the public subset of indexed `.lean` files. Broad terms
  can exceed GitHub's 1,000-result limit. The coverage CSV shows the largest
  reported count for each term. GitHub search does not index every branch or
  file. A repository name or README alone does not establish Lean content.

  补充 README 查询将 “Lean 4” 与科学词组合；代码检索使用公开索引 `.lean` 子集。宽词可能超过 GitHub 1,000 项上限，覆盖 CSV 给出每词最大报告数。检索不索引所有分支或文件；名称、README 不能独自证明 Lean 内容。

- Probe shortlisted repositories for their public fork parent, Lean language
  bytes, root modules, default commit, licence metadata and latest release.
  The release can differ from the default commit. Check the actual licence
  and individual declarations at a fixed revision before considering import.

  探查短名单仓库的公开 fork 父项、Lean 字节数、根模块、默认提交、许可元数据和最新发行版。发行版可能不同于默认提交。导入前在固定修订核查实际许可和逐条声明。

- The main table has one row per repository. The three field tables overlap.
  Quantum computing, circuits, algorithms and error correction are in physics.
  Chemistry and materials science can also apply. A dedicated quantum computing
  subset makes it possible to revisit exclusions from the older survey.
  A previous exclusion is historical metadata, not a veto.

  主表每仓库一行，三个学科表可重叠。量子计算、线路、算法和纠错属物理，也可能涉及化学、材料。独立量子计算子集方便重查旧排除；过去排除是历史元数据，不是永久否决。

- `context.csv` retains uncertain matches and archived projects. Forks and
  unresolved origins are excluded. The shortlist combines search signals. Compare it with library
  records, grouped census notes and existing declarations before admission.

  `context.csv` 保留不确定匹配和归档项目；fork 及来源未解决者排除。短名单综合检索信号，入库前与库记录、分组普查笔记和已有声明比较。

Open `REPORT.md` in the output directory or the adjacent `atlas-github-survey.zip`.
The report is a research aid and is not a tracked dataset. The metadata
probe and the release-tree check never fetch proof bodies. A tree count
excludes lakefile.lean, .lake, vendor, node_modules and third_party.
A partial tree only establishes a lower bound. Source searches can include
third-party code. Confirm the source, statement and reuse rights separately.

打开输出目录 `REPORT.md` 或邻近 `atlas-github-survey.zip`。报告是研究辅助，不是受版本控制的数据集。元数据探测和发行版树检查不取证明正文。树计数排除 lakefile.lean、.lake、vendor、node_modules、third_party；不完整树只给下界。源码检索可能包含第三方代码，须分别确认来源、陈述及复用权利。

## 分学科筛选 · Discipline screening

本轮快照见 [化学](../../census/survey/chem-screen.csv)、
[物理](../../census/survey/physics-screen.csv)、
[材料科学](../../census/survey/materials-screen.csv)。
[合并表](../../census/survey/screen-merged.csv)按仓库名忽略大小写归组，保留各学科判断。
同一仓库可能有多行，不能将行数当作独立仓库数。

Current discipline snapshots are [chemistry](../../census/survey/chem-screen.csv), [physics](../../census/survey/physics-screen.csv) and [materials](../../census/survey/materials-screen.csv). The [merged table](../../census/survey/screen-merged.csv) groups repository names case-insensitively and retains discipline decisions. Several rows can belong to one repository; row counts are not independent repository counts.

```sh
python3 scripts/survey/merge_screen.py
```

筛选仅使用已有检索快照和可用源码证据。优先核查和候选状态不代表已完成
逐声明审核。现有来源映射也不代表该库所有结果均已覆盖。纯数学排除针对
本项目科学范围，证据不足的条目继续待核。

Screening uses existing search snapshots and available source evidence only. Priority and candidate labels do not mean declaration-level review is complete. Existing source mappings do not mean every result in a library is covered. Pure-mathematics exclusions reflect this project's scientific scope; insufficient-evidence entries remain pending.

公开仓库不自动授予复制和再发布权限。无明确许可时保留来源链接及待确认状态。
复制前核对固定版本的许可、NOTICE、依赖及授权。筛选不会修改目录或运行 Lean。

Public visibility does not grant copying or redistribution rights. Without an explicit license, retain the source link and pending status. Before copying, check the pinned license, NOTICE, dependencies and permission. Screening does not alter the catalogue or run Lean.

合并表的 `atlas_import` 根据当前目录实时生成。`indexed` 表示已有导入理论，
`vendored-unmapped` 表示代码已引入但未映射理论，`registered-only` 表示仅登记，
`no-library-match` 表示未匹配到库。对应的 `library_ids`、`theory_ids` 和
`proposition_ids` 列提供定位。一个仓库已有部分成果入库时，仍需逐声明检查剩余内容。

The merged table generates `atlas_import` from the live catalogue: `indexed` means an imported theory exists, `vendored-unmapped` means code is present without a theory mapping, `registered-only` means registration only, and `no-library-match` means no matching library. `library_ids`, `theory_ids` and `proposition_ids` provide locations. Partial admission still requires declaration-level checking of the remaining content.

<a id="release-monitor"></a>

## 增量检查 · Incremental release monitor

建议每周查看新发布的仓库和已知库的版本变化，每月做一次全量普查（本页上文）。
目录更新后可以离线刷新。三者都不自动入库，当前未安装定时任务。

Weekly release checks, monthly full surveys and offline refresh after catalogue edits are recommended; none automatically admits results, and no scheduled task is installed.

`monitor.py` is a local, read-only discovery aid. It compares public, non-fork Lean repositories returned by GitHub repository search with `census/survey/search-hits.csv`, and compares latest releases of repositories in `census/survey/inventory.csv` and the live `census/libraries.toml` with the previous successful run. Its JSON report is a review queue only: it does not add catalogue entries, import code, or change CI.

`monitor.py` 是本地只读发现工具，将 GitHub 仓库检索返回的公开非 fork Lean 仓库与 `census/survey/search-hits.csv` 比较，并将 `census/survey/inventory.csv` 及实时 `census/libraries.toml` 中仓库的最新发行版与上次成功运行比较。JSON 报告只是审核队列，不加目录条目、不导入代码、不改 CI。

The two CSV files are the census baseline. Unresolved URLs in the inventory need manual follow-up. Search hits are noisy. Check the scientific scope of each lead, including quantum computing within physics. Preserve the CSV headers and update the baseline through the survey review process. The monitor keeps its successful-run state and latest report under ignored `build/` by default; both paths can be overridden so scheduled runs can store them elsewhere.

两个 CSV 是普查基线。库存未解决 URL 须人工追踪。命中有噪声，每条线索都须检查科学范围，物理包含量子计算。保留 CSV 表头，基线通过调查审核流程更新。默认成功状态及最新报告存在被忽略的 `build/`；路径可覆盖以供调度任务另存。

<a id="run"></a>

### 运行 · Run

Python 3.11+ and authenticated GitHub CLI are required. Run from any directory:

要求 Python 3.11+ 和已认证 GitHub CLI，可从任意目录运行：

```sh
python3 /path/to/atlas-coelestis/scripts/survey/monitor.py
```

For an isolated state/report location:

如需独立的状态和报告位置：

```sh
python3 scripts/survey/monitor.py --state /path/to/state.json --output /path/to/report.json
```

Exit status is nonzero on API, state, or baseline errors. API failures abort before either output is written. Search uses the distinct query terms recorded in the baseline CSV and checks the 1,000-result cap for each term; a capped query stops the run instead of silently omitting results. Latest releases are fetched with `gh api graphql` in batches of 20, so install and authenticate GitHub CLI (`gh auth login`). Known libraries are checked even when search does not return them. The report compares their release tag against the baseline URL on the first run, then against saved state; missing releases do not erase the last observed tag.

API、状态或基线错误时退出非零；API 失败在写任一输出前中止。检索使用基线 CSV 中不同查询词，逐词检查 1,000 项上限；达到上限即停止，不静默漏项。最新发行版通过 `gh api graphql` 每批 20 个获取，须安装并认证 CLI（`gh auth login`）。已知库即使未被检索返回也检查。首轮将发行版标签与基线 URL 比，之后与保存状态比；发行版缺失不清除最后观察标签。

<a id="local-scheduling"></a>

### 本地调度 · Local scheduling

A weekly release check and a monthly full survey (above) are
suggested once the process is frozen. Neither is scheduled by this repository.
The monitor writes `build/survey-monitor-latest.json` and keeps its independent
baseline in `build/survey-monitor-state.json`. Retain the state file between
checks. A successful monitor run does not advance the full survey baseline.

流程冻结后建议每周发行版检查、每月全量调查，但本仓库未调度。监测器写 `build/survey-monitor-latest.json`，在 `build/survey-monitor-state.json` 维护独立基线；检查间保留状态文件。监测成功不推进全量普查基线。

Keep credentials in GitHub CLI's protected credential store or the user's protected environment rather than committing them. Review the report manually before changing the census. This monitor intentionally has no automatic imports or scheduled CI workflow.

凭据保存在 GitHub CLI 保护存储或用户受保护环境中，不提交。变更普查前人工审阅报告。监测器没有自动导入或定时 CI 工作流。

<a id="importing-selected-results"></a>

### 导入选定结果 · Importing selected results

After screening the public inventory (above), use the
[Python admission workflow](ADMISSION.md) to prepare a reviewable patch,
verify selected declarations, and explicitly apply an unchanged upstream import.


筛选公开库存后，使用 [Python 入库流程](ADMISSION.md)准备可审查补丁、验证选定声明，再显式应用未修改的上游导入。
