# Public Lean inventory · 化学、物理、材料科学

按化学、物理、材料科学三个方向检索。同一仓库可以横跨多个方向，在总表只计一次。
量子计算属物理，涵盖量子线路、算法、纠错和量子信息。旧普查中的排除记录可重新评估。

**先看本轮输出目录的 `physical.md` 或 `physical.csv`。** 这份复验清单来自
[物质科学选录](../../census/survey/physical-selection.csv)。每项都要有具体的科学对象、
Lean 声明、固定版本和适用范围。P0 优先复验，P1 后续核查，compare 先与已有理论比较。
宽检索的关键词命中仅供发现线索。正式引入另走[入库流程](ADMISSION.md)。

The sweep is separate from the release monitor. It never imports a library or
changes a scientific record. Use Python 3.11+. Online runs require an authenticated GitHub CLI.
All GitHub queries are read-only. Only public records are retained. Never run
code from a search hit. Raw results stay in ignored `build/github-sweep/`.

<a id="repeatable-runs"></a>

## 周期复查 · Repeatable runs

以下是建议的维护节奏，尚未启用自动调度。按需要在仓库根目录选择一条命令。
首次在新环境运行全量普查，之后才能离线刷新。联网检索需已登录的 GitHub CLI。
这些命令都不会入库、运行 Lean 或修改证明快照。

Choose one command from the repository root. This cadence is a proposal. No
schedule is installed. Start with a full scan on a fresh checkout.

| 时机 · When | 命令 · Command | 先看这里 · First output |
|---|---|---|
| 每周检查新发行版 · Weekly release check | `python3 scripts/survey/monitor.py` | `build/survey-monitor-latest.json` |
| 目录变动后离线刷新 · Offline after catalogue edits | `python3 scripts/survey/run.py --refresh` | `build/github-sweep/refreshed/changes.csv` |
| 每月全量普查 · Monthly discovery | `python3 scripts/survey/run.py --full` | `build/github-sweep/runs/YYYY-MM-DD/REPORT.md` |

`changes.csv` 对照上一轮成功的全量普查。先看 `field` 为 `atlas` 的状态变化，再看新仓库、
发行版、提交和许可。首次没有可比较的基线时，差异表只有表头。离线刷新不会改变基线。
每周的[增量检查](README.md)独立保存状态，不能替代全量普查。

- **Refresh** reads the most recent successful scan, falling back to the original
  local cache. It writes a separate report in `build/github-sweep/refreshed/`.
  It never contacts GitHub or advances the scan date. A fresh checkout needs
  a full scan first.
- **Full** runs the language and README queries, REST reconciliation, source
  searches, metadata checks, screening and release-tree inspection. It then
  refreshes the curated shortlist and packages the results. Each UTC date
  has its own folder under `build/github-sweep/runs/`. Repeating the command
  resumes an incomplete day. Do not start overlapping scans. A successful
  run advances `runs/latest` only after the ZIP passes its integrity check.
- Compare `changes.csv` against the preceding complete scan. Review changes
  in catalogue status separately from new repository names, changed releases,
  default commits and licences. Disappearance from screening does not prove
  deletion. The first run without a baseline has an empty change list.
- For review start with `physical.md` and check the exact declarations.
  The broader keyword results in `screen.csv` are only leads. The lightweight
  monitor in [README.md](README.md) is separate. No schedule is installed.

## 检索边界 · Coverage limits

- The repository search excludes forks and searches archived repositories and
  projects without releases. It subdivides creation time down to seconds
  whenever a query reports over 950 hits, then follows cursors. Compare the
  reported and retrieved counts in each coverage file. GitHub's index changes
  during a run. The creation cutoff is not a historical snapshot.
- Supplemental README queries look for “Lean 4” together with science terms.
  Code searches use the public subset of indexed `.lean` files. Broad terms
  can exceed GitHub's 1,000-result limit. The coverage CSV shows the largest
  reported count for each term. GitHub search does not index every branch or
  file. A repository name or README alone does not establish Lean content.
- Probe shortlisted repositories for their public fork parent, Lean language
  bytes, root modules, default commit, licence metadata and latest release.
  The release can differ from the default commit. Check the actual licence
  and individual declarations at a fixed revision before considering import.
- The main table has one row per repository. The three field tables overlap.
  Quantum computing, circuits, algorithms and error correction are in physics.
  Chemistry and materials science can also apply. A dedicated quantum computing
  subset makes it possible to revisit exclusions from the older survey.
  A previous exclusion is historical metadata, not a veto.
- `context.csv` retains uncertain matches and archived projects. Forks and
  unresolved origins are excluded. The shortlist combines search signals. Compare it with library
  records, grouped census notes and existing declarations before admission.


Open `REPORT.md` in the output directory or the adjacent `atlas-github-survey.zip`.
The report is a research aid and is not a tracked dataset. The metadata
probe and the release-tree check never fetch proof bodies. A tree count
excludes lakefile.lean, .lake, vendor, node_modules and third_party.
A partial tree only establishes a lower bound. Source searches can include
third-party code. Confirm the source, statement and reuse rights separately.

## 分学科筛选 · Discipline screening

本轮快照见 [化学](../../census/survey/chem-screen.csv)、
[物理](../../census/survey/physics-screen.csv)、
[材料科学](../../census/survey/materials-screen.csv)。
[合并表](../../census/survey/screen-merged.csv)按仓库名忽略大小写归组，保留各学科判断。
同一仓库可能有多行，不能将行数当作独立仓库数。

```sh
python3 scripts/survey/merge_screen.py
```

筛选仅使用已有检索快照和可用源码证据。优先核查和候选状态不代表已完成
逐声明审核。现有来源映射也不代表该库所有结果均已覆盖。纯数学排除针对
本项目科学范围，证据不足的条目继续待核。

公开仓库不自动授予复制和再发布权限。无明确许可时保留来源链接及待确认状态。
复制前核对固定版本的许可、NOTICE、依赖及授权。筛选不会修改目录或运行 Lean。

合并表的 `atlas_import` 根据当前目录实时生成。`indexed` 表示已有导入理论，
`vendored-unmapped` 表示代码已引入但未映射理论，`registered-only` 表示仅登记，
`no-library-match` 表示未匹配到库。对应的 `library_ids`、`theory_ids` 和
`proposition_ids` 列提供定位。一个仓库已有部分成果入库时，仍需逐声明检查剩余内容。
