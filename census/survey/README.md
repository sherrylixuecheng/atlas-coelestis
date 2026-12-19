# 物质科学发行版普查 · Physical-science releases

这份记录保留首轮筛选当时的判断。最新范围见[周期普查](../../scripts/survey/README-sweep.md)。
量子计算归入物理，旧的排除标签不影响后续复查。

This page preserves the original screening decisions. The [current survey](../../scripts/survey/README-sweep.md)
includes quantum computing under physics and allows earlier exclusions to be reconsidered.

2026-12-15 · 只纳入有明确物理、化学或材料科学对象的结果。纯数学、
通用计算工具及尚无具体物理结论的工作保留在检索底表，避免重复排查。
仓库标题、发布说明和静态扫描均不能代替逐条核验。

本轮 303 个检索结果中，2 个已关联目录，12 个登记为参考，1 个因许可不明暂缓，
36 个待进一步核对，252 个移出本轮候选。检索结果包含误命中，不计入科学库总数。

This is a dated discovery record. The scientific selection concerns physical
models, observables and laws in physics, chemistry and materials science.
A theorem about a matrix, lattice or algorithm alone does not qualify.
The metadata can miss relevant projects. An exclusion is a decision for this
pass only, never a judgment on the quality of the work.

- [Inventory](inventory.csv) freezes the original primary GitHub URLs before
  this batch, including redirects and unresolved URLs. See the [merged candidate
  screen](screen-merged.csv) for current progress.
- [Search hits](search-hits.csv) records public non-fork repositories returned
  by the listed keyword queries with GitHub language Lean and a latest release.
  Known primary URLs and Atlas itself were removed. Git tags without a release,
  private work, forks, and projects with unexpected names can be missed.
- [Triage](triage.csv) retains one decision per hit. Reasons include abbreviated
  upstream descriptions, which can contain unverified claims. Only rows marked
  `mapped` have a new catalogue mapping. `reference` means source-inspected only.
  `blocked` lacks a usable licence.
  `review` requires a closer scientific and provenance check. `exclude` is outside
  this pass. Neither review nor exclusion creates a public theory record.
- [Release audit](audit.csv) records fourteen pinned tags, including three rejected
  candidates. Twelve came from the search; two existing inventory repositories are
  also appear in the [inventory](inventory.csv). Their release URLs come from that
  inventory and their commits from the [library registry](../libraries.toml).
  These historical records do not verify current tag targets.
  Counts apply to whole archives and can include examples, ancillary
  projects and tests. A lexical scan can miss indirect dependencies and cannot
  certify a proof. GitHub checks belong to the upstream commit and may exercise
  only part of it.
- [Second batch](review-audit.csv) covers 43 further candidates, including
  six promoted to source records. Two large releases received tree checks
  only. The [Ising series tag](https://github.com/LeoLam233/ising-bulk-natural-boundary/tree/ht22-pser-f001-v1.0.0)
  contains 3,458 Lean paths and the [mixed-spin tag](https://github.com/aenictusGitHub/mixed-spin-anticoherence/tree/v2.1.0)
  contains 34, including build files. Neither tree was truncated.
- [Run the monitor](../../scripts/survey/README-sweep.md#release-monitor) to discover new releases
  locally. No automatic imports or scheduled GitHub builds.

## From release to catalogue

| Library | Physical scope and disposition |
|---|---|
| EnglundPhysics | AM-32.1 bounds multiphoton counts under a Poisson model. Only the selected module is imported. |
| IsingMatchingCoexistence | CP-23.1 checks the 3×3 spin box. CP-23.2 assumes event duality and symmetries for a separate integer-weight identity. No infinite-volume claim. |
| ZeroOneCRNT | Compare KN-02 with the local stability criterion for one reaction network. |
| ThermalizingUnitaries | A thermal marginal result explicitly assumes Kirwan symmetric convexity. |
| LeanSolid | Compare EA-01 with Betti reciprocity, which requires additional elastic state assumptions. |
| BlasiusWeyl | FL-23 is a reduction. Uniqueness of the reduced solution is a different question. |
| LongRange1D | Inspect the exact interaction and convergence hypotheses of the one-dimensional quantum model. |
| FiniteLatticeCovariance | Keep the massive finite Gaussian lattice distinct from continuum interacting fields. |
| LatticeFracture | Compare EA-06 with a particular harmonic-chain crack-speed law. |

The second batch also records continuum DFT stability (FormalChemPDE),
a phase-field fracture variation (LeanPF), normalization of Hubbard atom occupation weights
(HubbardAtomLean), four-spin measurement bounds (FourSpin), spin Wigner
negativity (SpinWigner). The adhesive contact release has no Lean files.
Its later development branch contains a force-coefficient lemma.
FlatbandCLS is licence-blocked. Its selected theorem uses an eigenstate
condition on the support and needs a separate check away from the support.

For the first two entries, run `lake build EnglundPhysics IsingMatchingCoexistence`.
The three mapped declarations depend only on propext, Classical.choice and
Quot.sound on the Atlas toolchain. The spin geometry is independently checked
by `tests/test_physical_releases.py`. Human scientific review remains pending.
See [source records](../raw/physical_releases.json) for exact paths and tags.

## 从 GitHub 清单导出 · Library export

运行 `python3.13 scripts/survey/merge_screen.py` 更新 [GitHub 合并清单](screen-merged.csv)，
再从中导出[实际使用的 Lean 库](used-libraries.csv)。`origin=search` 表示本轮检索命中，
`supplement` 表示已采用但检索未命中的来源。补录行在同一张表中，不增加检索命中数。
同一仓库被多个学科收录时只导出一次。保留已复制到项目的库和直接 Lake 依赖
（`vendored`、`require`），包括未单独关联科学命题的支持库。间接依赖见
[Lake 清单](../../lake-manifest.json)。

The screen separates discovery evidence (`license`, `screen_revision`, `screen_release`)
from registered source metadata (`source_url`, `recorded_license`, `version_pin`).
Blank discovery fields mean no value was recorded. The version pin can describe the Lean
toolchain. Use `commit` and `pinned_source` to identify the exact revision. For direct Lake
dependencies the revision comes from the Lake manifest. Check local notices and porting
notes listed in `local_attribution` before reuse. The export stops on incomplete adopted
source metadata or conflicting rows. See [the licence register](../../docs/generated/source-licenses.md).

## 入库状态 · Admission status

只统计[合并筛选表](screen-merged.csv)中的仓库。按仓库全名忽略大小写去重，用当前目录的
导入来源核对关联。未关联仓库中，任一学科标记为 `review` 即计入待查标记数。
[来源登记表](../../docs/generated/libraries.md)保留版本、许可和历史分级，不再用于计算待入库数量。
`indexed` 表示已有目录理论关联，后续默认跳过该库。
各学科表的 `decision` 使用 `already-indexed`（已入库）、`hold`（暂缓）、
`exclude`（排除）和 `merge-pending`（待合并）记录已完成审阅的决定。
暂缓须写明许可、移植等具体障碍。待合并须列出可能冲突的现有来源或理论。
待验证的科学候选应继续验证，验证通过且无冲突后入库。科学人工审核状态独立记录。

Use `atlas_import` and catalogue IDs in the merged table to avoid duplicate imports.
The four decisions distinguish indexed results, holds, exclusions and possible
catalogue conflicts. Verify eligible candidates before admission. An import does
not imply human scientific approval. Regenerate the merged table with
`python3 scripts/survey/merge_screen.py` after catalogue changes.
