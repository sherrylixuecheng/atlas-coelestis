# 物质科学发行版普查 · Physical-science releases

这份记录保留首轮筛选当时的判断。最新范围见[周期普查](../../scripts/survey/README-sweep.md)。
量子计算归入物理，旧的排除标签不影响后续复查。

This page preserves the original screening decisions. The [current survey](../../scripts/survey/README-sweep.md)
includes quantum computing under physics and allows earlier exclusions to be reconsidered.

2026-12-15 · 只纳入有明确物理、化学或材料科学对象的结果。纯数学、
通用计算工具及尚无具体物理结论的工作保留在检索底表，避免重复排查。
仓库标题、发布说明和静态扫描均不能代替逐条核验。

The 2026-12-15 pass selects results with explicit physics, chemistry or materials-science objects. Pure mathematics, general computational tools and work without concrete physical conclusions remain in the search ledger to avoid repeated screening. Repository titles, release notes and static scans cannot replace declaration-level verification.

本轮 303 个检索结果中，2 个已关联目录，12 个登记为参考，1 个因许可不明暂缓，
36 个待进一步核对，252 个移出本轮候选。检索结果包含误命中，不计入科学库总数。

Of 303 search hits, 2 were linked to the catalogue, 12 registered as references, 1 held for unclear licensing, 36 left for closer checking and 252 removed from this pass. False positives are included in search hits; these counts are not scientific-library totals.

This is a dated discovery record. The scientific selection concerns physical
models, observables and laws in physics, chemistry and materials science.
A theorem about a matrix, lattice or algorithm alone does not qualify.
The metadata can miss relevant projects. An exclusion is a decision for this
pass only, never a judgment on the quality of the work.

这是有日期的发现记录。科学选录关注物理、化学、材料科学中的模型、可观测量和定律；只有矩阵、格点或算法定理并不足够。元数据可能遗漏相关项目。本轮排除只代表本轮决定，不评价工作质量。

- [Inventory](inventory.csv) freezes the original primary GitHub URLs before
  this batch, including redirects and unresolved URLs. See the [merged candidate
  screen](screen-merged.csv) for current progress.

  [库存清单](inventory.csv)固定本批开始前的原始 GitHub 主 URL，包括重定向及未解决链接；当前进展见[合并筛选表](screen-merged.csv)。

- [Search hits](search-hits.csv) records public non-fork repositories returned
  by the listed keyword queries with GitHub language Lean and a latest release.
  Known primary URLs and Atlas itself were removed. Git tags without a release,
  private work, forks, and projects with unexpected names can be missed.

  [检索命中](search-hits.csv)记录列明关键词查询返回的公开非 fork 仓库，要求 GitHub 语言为 Lean 且有最新发行版；移除已知主 URL 和 Atlas 自身。只有 Git 标签没有发行版、私有项目、fork 或名称意外的项目可能遗漏。

- [Triage](triage.csv) retains one decision per hit. Reasons include abbreviated
  upstream descriptions, which can contain unverified claims. Only rows marked
  `mapped` have a new catalogue mapping. `reference` means source-inspected only.
  `blocked` lacks a usable licence.
  `review` requires a closer scientific and provenance check. `exclude` is outside
  this pass. Neither review nor exclusion creates a public theory record.

  [初筛](triage.csv)每个命中保留一个决定。理由包含上游简介缩写，可能有未经核验的主张。仅 `mapped` 行有新目录映射；`reference` 只表示审阅过源码；`blocked` 缺可用许可；`review` 需进一步科学及来源审查；`exclude` 不在本轮范围。待审或排除都不创建公开理论记录。

- [Release audit](audit.csv) records fourteen pinned tags, including three rejected
  candidates. Twelve came from the search; two existing inventory repositories also appear in the [inventory](inventory.csv). Their release URLs come from that
  inventory and their commits from the [library registry](../libraries.toml).
  These historical records do not verify current tag targets.
  Counts apply to whole archives and can include examples, ancillary
  projects and tests. A lexical scan can miss indirect dependencies and cannot
  certify a proof. GitHub checks belong to the upstream commit and may exercise
  only part of it.

  [发行版审计](audit.csv)记录十四个固定标签，含三个被拒候选。十二个来自检索，两个已有库存仓库亦列于[清单](inventory.csv)。其发行版 URL 来自库存，提交来自[库登记](../libraries.toml)。历史记录不验证当前标签指向。计数覆盖整个归档，可能含示例、附属项目及测试。词法扫描可能漏掉间接依赖，不能认证证明；GitHub 检查属于上游提交，可能只覆盖部分内容。

- [Second batch](review-audit.csv) covers 43 further candidates, including
  six promoted to source records. Two large releases received tree checks
  only. The [Ising series tag](https://github.com/LeoLam233/ising-bulk-natural-boundary/tree/ht22-pser-f001-v1.0.0)
  contains 3,458 Lean paths and the [mixed-spin tag](https://github.com/aenictusGitHub/mixed-spin-anticoherence/tree/v2.1.0)
  contains 34, including build files. Neither tree was truncated.

  [第二批](review-audit.csv)覆盖另 43 个候选，六个提升为来源记录。两个大发行版只检查文件树：[Ising 系列标签](https://github.com/LeoLam233/ising-bulk-natural-boundary/tree/ht22-pser-f001-v1.0.0)含 3,458 个 Lean 路径，[混合自旋标签](https://github.com/aenictusGitHub/mixed-spin-anticoherence/tree/v2.1.0)含 34 个，均包括构建文件，文件树均未截断。

- [Run the monitor](../../scripts/survey/README-sweep.md#release-monitor) to discover new releases
  locally. No automatic imports or scheduled GitHub builds.

  本地[运行监测器](../../scripts/survey/README-sweep.md#release-monitor)发现新发行版；不自动导入，也不安排 GitHub 定时构建。

<a id="from-release-to-catalogue"></a>

## 从发行版到目录 · From release to catalogue

| Library · 库 | Physical scope and disposition · 物理范围与处理 |
|---|---|
| EnglundPhysics | AM-32.1 bounds multiphoton counts under a Poisson model. Only the selected module is imported.<br>AM-32.1 是 Poisson 模型下多光子计数界，只导入选定模块。 |
| IsingMatchingCoexistence | CP-23.1 checks the 3×3 spin box. CP-23.2 assumes event duality and symmetries for a separate integer-weight identity. No infinite-volume claim.<br>CP-23.1 检查 3×3 自旋盒；CP-23.2 在另一个整数权重恒等式中假设事件对偶及对称性，不主张无限体积结果。 |
| ZeroOneCRNT | Compare KN-02 with the local stability criterion for one reaction network.<br>比较 KN-02 与单个反应网络的局部稳定判据。 |
| ThermalizingUnitaries | A thermal marginal result explicitly assumes Kirwan symmetric convexity.<br>热边际结果明确假设 Kirwan 对称凸性。 |
| LeanSolid | Compare EA-01 with Betti reciprocity, which requires additional elastic state assumptions.<br>比较 EA-01 与需要额外弹性状态假设的 Betti 互等性。 |
| BlasiusWeyl | FL-23 is a reduction. Uniqueness of the reduced solution is a different question.<br>FL-23 是约化，约化解唯一性另论。 |
| LongRange1D | Inspect the exact interaction and convergence hypotheses of the one-dimensional quantum model.<br>检查一维量子模型的确切相互作用和收敛假设。 |
| FiniteLatticeCovariance | Keep the massive finite Gaussian lattice distinct from continuum interacting fields.<br>有质量有限 Gaussian 格点与连续相互作用场须区分。 |
| LatticeFracture | Compare EA-06 with a particular harmonic-chain crack-speed law.<br>比较 EA-06 与特定谐振链裂纹速度定律。 |

The second batch also records continuum DFT stability (FormalChemPDE),
a phase-field fracture variation (LeanPF), normalization of Hubbard atom occupation weights
(HubbardAtomLean), four-spin measurement bounds (FourSpin), spin Wigner
negativity (SpinWigner). The adhesive contact release has no Lean files.
Its later development branch contains a force-coefficient lemma.
FlatbandCLS is licence-blocked. Its selected theorem uses an eigenstate
condition on the support and needs a separate check away from the support.

第二批还记录连续 DFT 稳定性（FormalChemPDE）、相场断裂变分（LeanPF）、Hubbard 原子占据权重归一化（HubbardAtomLean）、四自旋测量界（FourSpin）及自旋 Wigner 负性（SpinWigner）。黏附接触发行版没有 Lean 文件，其后续开发分支有力系数引理。FlatbandCLS 因许可受阻，选定定理使用支撑集内的本征态条件，支撑集外须另查。

For the first two entries, run `lake build EnglundPhysics IsingMatchingCoexistence`.
The three mapped declarations depend only on propext, Classical.choice and
Quot.sound on the Atlas toolchain. The spin geometry is independently checked
by `tests/test_physical_releases.py`. Human scientific review remains pending.
See [source records](../raw/physical_releases.json) for exact paths and tags.

前两项运行 `lake build EnglundPhysics IsingMatchingCoexistence`。三个已映射声明在 Atlas 工具链只依赖 propext、Classical.choice、Quot.sound。`tests/test_physical_releases.py` 独立检查自旋几何。人工科学审核仍待完成。确切路径及标签见[来源记录](../raw/physical_releases.json)。

## 从 GitHub 清单导出 · Library export

运行 `python3.13 scripts/survey/merge_screen.py` 更新 [GitHub 合并清单](screen-merged.csv)，
再从中导出[实际使用的 Lean 库](used-libraries.csv)。`origin=search` 表示本轮检索命中，
`supplement` 表示已采用但检索未命中的来源。补录行在同一张表中，不增加检索命中数。
同一仓库被多个学科收录时只导出一次。保留已复制到项目的库和直接 Lake 依赖
（`vendored`、`require`），包括未单独关联科学命题的支持库。间接依赖见
[Lake 清单](../../lake-manifest.json)。

Run `python3.13 scripts/survey/merge_screen.py` to update the [merged GitHub ledger](screen-merged.csv), then export [Lean libraries actually used](used-libraries.csv). `origin=search` denotes a search hit; `supplement` denotes an adopted source missed by the search. Supplemental rows share the table but do not increase hit counts. A repository admitted in several disciplines is exported once. The export retains copied libraries and direct Lake dependencies (`vendored`, `require`), including support libraries without separately mapped scientific propositions. Transitive dependencies are in the [Lake manifest](../../lake-manifest.json).

The screen separates discovery evidence (`license`, `screen_revision`, `screen_release`)
from registered source metadata (`source_url`, `recorded_license`, `version_pin`).
Blank discovery fields mean no value was recorded. The version pin can describe the Lean
toolchain. Use `commit` and `pinned_source` to identify the exact revision. For direct Lake
dependencies the revision comes from the Lake manifest. Check local notices and porting
notes listed in `local_attribution` before reuse. The export stops on incomplete adopted
source metadata or conflicting rows. See [the licence register](../../docs/generated/source-licenses.md).

筛选表区分发现证据（`license`、`screen_revision`、`screen_release`）与登记来源元数据（`source_url`、`recorded_license`、`version_pin`）。发现字段为空表示未登记值；版本 pin 可能描述 Lean 工具链，确切修订看 `commit` 和 `pinned_source`。直接 Lake 依赖的修订取自 Lake 清单。复用前核查 `local_attribution` 所列本地声明和移植笔记。采用来源元数据不全或行冲突时导出停止。见[许可登记](../../docs/generated/source-licenses.md)。

## 入库状态 · Admission status

只统计[合并筛选表](screen-merged.csv)中的仓库。按仓库全名忽略大小写去重，用当前目录的
导入来源核对关联。未关联仓库中，任一学科标记为 `review` 即计入待查标记数。
[来源登记表](../../docs/generated/libraries.md)保留版本、许可和历史分级，不再用于计算待入库数量。
`indexed` 表示已有目录理论关联，后续默认跳过该库。
各学科表的 `decision` 使用 `already-indexed`（已入库）、`hold`（暂缓）、
`exclude`（排除）和 `merge-pending`（待合并）记录已完成审阅的决定。
暂缓须写明许可、移植等具体障碍。待合并须列出可能冲突的现有来源或理论。
待验证的科学候选应继续验证，验证通过且无冲突后入库。科学人工审核状态独立记录。

Admission counts use only repositories in the [merged screening table](screen-merged.csv), deduplicated case-insensitively by full repository name and matched against current catalogue import sources. An unmapped repository with `review` in any discipline counts as awaiting checking. The [source register](../../docs/generated/libraries.md) retains versions, licenses and historical tiers, but no longer determines pending-admission counts. `indexed` means a catalogue theory link exists and the library is skipped by default subsequently. Per-discipline `decision` values `already-indexed`, `hold`, `exclude` and `merge-pending` record completed reviews. Holds must state specific licensing/porting obstacles; pending merges must identify potentially conflicting sources or theories. Scientific candidates awaiting verification should continue through verification and be admitted after passing without conflict. Human scientific review is recorded independently.

Use `atlas_import` and catalogue IDs in the merged table to avoid duplicate imports.
The four decisions distinguish indexed results, holds, exclusions and possible
catalogue conflicts. Verify eligible candidates before admission. An import does
not imply human scientific approval. Regenerate the merged table with
`python3 scripts/survey/merge_screen.py` after catalogue changes.


用合并表的 `atlas_import` 和目录 ID 避免重复导入。四种决定区分已索引、暂缓、排除和潜在目录冲突；合格候选入库前须验证。导入不表示人工科学批准。目录变化后运行 `python3 scripts/survey/merge_screen.py` 重建合并表。
