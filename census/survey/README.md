# Physical-science releases · 物质科学发行版普查

The [current survey](../../scripts/survey/README-sweep.md) includes quantum computing under physics. Historical screening decisions describe the search at the time. A keyword hit or release tag alone cannot establish a scientific result. Check the [pinned sources](../raw/physical_releases.json) and [catalogue](../../catalog/) for the exact declaration and assumptions.

[当前普查](../../scripts/survey/README-sweep.md)将量子计算归入物理。历史筛选记录只反映当时的检索范围。关键词命中或发行标签不能证明科学结论。请结合[固定版本的来源](../raw/physical_releases.json)和[目录](../../catalog/)核查具体声明与前提。

| Evidence · 证据 | Contents · 内容 |
|---|---|
| [Inventory](inventory.csv) | Original repository URLs, including redirects and unresolved links · 原始仓库网址，含重定向和未解析链接 |
| [Search hits](search-hits.csv) | Public non-fork Lean repositories with a release, excluding known URLs and Atlas · 已有发行版的公开非分叉 Lean 仓库，排除已知网址和 Atlas 自身 |
| [Triage](triage.csv) | Historical decisions per hit. Upstream descriptions can contain unverified claims · 各命中的历史筛选决定，上游简介可能包含未经核验的主张 |
| [Release audit](audit.csv) · [Additional sources](review-audit.csv) | Pinned revisions and source checks. Independent scientific review is recorded separately · 固定版本及源码核查记录，独立科学审核另行登记 |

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
