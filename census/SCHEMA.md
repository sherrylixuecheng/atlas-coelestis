# Census format

[中文](#zh) · [English](#en)

<a id="en"></a>

`census/raw/<area>.json` holds one survey area each (`chemistry`, `quantum`, `classical`, and
`materials_sweep` for materials plus a cross-cutting sweep). `scripts/build_census.py` merges them into `census/sources.json` and
`docs/generated/census.md`; never edit those two by hand.

Each raw file:

```json
{
  "area": "...", "searched": "date, queries and sources used",
  "entries": [{
    "name": "repo or project", "url": "https://...",
    "kind": "library | paper-artifact | benchmark | mathlib-area | lean3",
    "license": "Apache-2.0 | MIT | none | unknown", "lean_version": "from lean-toolchain or unknown",
    "last_push": "YYYY-MM-DD or unknown", "size": "files / lines or unknown", "sorry": "0 | N | unchecked",
    "directions": [{"n": 43, "items": ["Bloch theorem (proved)", "..."]}],
    "paper": "verified DOI or arXiv id, or null",
    "evidence": ["URLs or paths actually read"],
    "notes": "importability, caveats, README claims vs source"
  }],
  "gaps": [{"n": 35, "note": "what was looked for and not found"}]
}
```

Rules used by the surveys: theory libraries come first and problem sets are `kind = "benchmark"`; nothing
is cloned or built, so depth comes from source files, docstrings and READMEs and says which; every
paper is verified through an API or marked `[UNVERIFIED]`; licence `none` means the code cannot be
imported without permission. Every direction of an area appears in an entry or in `gaps`.

The first census (2026-12-12) was run as four parallel surveys with the shared brief kept in this format.

## Import list

`census/libraries.toml` is the hand-curated import list: one `[[library]]` per repository with `id`
(the prefix used in a catalogue `from`), `name`, `repo`, `license`, `pin` (upstream Lean version),
`directions`, `covers`, `tier` (0 in use, 1 import next, 2 later, 3 selective or reference), `plan`
(`require | vendored | porting | port | dependency | reference | blocked`), `census` (the URL of the
`sources.json` entry the facts come from), optional `note`, and `commit`: the full upstream commit
copied into `vendor/`, required for `vendored` and `porting` and recorded nowhere else (a `require`d
library's commit is in `lake-manifest.json`). `scripts/build_census.py` checks it and
renders `docs/generated/libraries.md`.

## Public release surveys

[The December 2026 release survey](survey/README.md) keeps discovery records apart
from the curated inputs. A search hit, a static scan and a successful upstream
job do not authorize a `from` link. Record only the physical statements actually
checked in a local build. Cite unchanged imports through the original library.

For recurring discovery, the [monitor](../scripts/survey/README-sweep.md#release-monitor) checks
changes in repositories and releases. The [sweep](../scripts/survey/README-sweep.md)
supports offline `--refresh` and a new public `--full` scan. No schedule is installed. Review shortlisted declarations against
their sources and existing entries before using the
[admission workflow](../scripts/survey/ADMISSION.md) to prepare, verify and
explicitly apply an import. Record scientific review separately.

---

<a id="zh"></a>

## 中文说明

`census/raw/<area>.json` 每个文件对应一个调查领域：`chemistry`、`quantum`、`classical`，以及兼含跨领域检索的材料调查 `materials_sweep`。`scripts/build_census.py` 将这些文件合并为 `census/sources.json` 和 `docs/generated/census.md`；不得手工修改这两个生成文件。

每份原始文件使用上方 JSON 格式。`area` 是领域，`searched` 记录日期、查询和使用的来源；`entries` 记录项目名称、URL、类型、许可、Lean 版本、最近推送日期、规模、`sorry` 情况、方向及覆盖条目、已核验论文标识、实际阅读的证据和可导入性说明。`gaps` 记录检索过但未找到成果的方向。未知值按示例明确标记。

调查规则：优先理论库；习题集标记为 `kind = "benchmark"`。不克隆或构建代码，审查深度来自源码、文档字符串和 README，并注明依据。每篇论文通过 API 核验，或标为 `[UNVERIFIED]`。许可为 `none` 表示未获授权前不得导入代码。领域中的每个方向必须出现在条目或 `gaps` 中。首次普查于 2026-12-12 分四组并行执行，共同任务说明采用此格式。

### 导入清单

`census/libraries.toml` 是人工维护的导入清单，每个仓库对应一个 `[[library]]`。字段包括 `id`（目录 `from` 使用的前缀）、`name`、`repo`、`license`、`pin`（上游 Lean 版本）、`directions`、`covers`、`tier`（0 正在使用、1 下一批导入、2 后续、3 选择性使用或参考）、`plan`（`require | vendored | porting | port | dependency | reference | blocked`）、`census`（事实来源的 `sources.json` 条目 URL）、可选 `note` 和 `commit`。`commit` 是复制到 `vendor/` 的完整上游提交号，`vendored` 和 `porting` 必填且不在其他位置登记；`require` 库的提交在 `lake-manifest.json`。`scripts/build_census.py` 检查清单并生成 `docs/generated/libraries.md`。

### 公开发行版调查

[2026 年 12 月发行版调查](survey/README.md)将发现记录与人工维护输入分开。检索命中、静态扫描或上游任务成功，都不足以授权建立 `from` 链接。只登记经过本地构建实际核验的物理声明；未修改的导入应引用原始库。

持续发现使用[监测器](../scripts/survey/README-sweep.md#release-monitor)检查仓库和发行版变化；[普查工具](../scripts/survey/README-sweep.md)支持离线 `--refresh` 和新一轮公开 `--full` 检索。目前没有安装定时任务。进入[入库流程](../scripts/survey/ADMISSION.md)准备、验证并显式应用导入前，应将候选声明与来源和现有条目逐项比较。科学审核单独记录。
