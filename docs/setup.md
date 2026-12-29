# Requirements and setup · 依赖要求与环境配置

[中文](#zh) · [English](#en)

<a id="en"></a>

Run `scripts/doctor.sh` from the repository root to verify every requirement in the table below and print anything missing.

## What you need

| Requirement | Version | Used for |
|---|---|---|
| [elan](https://github.com/leanprover/elan) | any recent | Lean version manager; installs the toolchain pinned in `lean-toolchain` |
| Lean | `v4.37.0-rc2` (`lean-toolchain`) | building `Coelestis`, `CoelestisShared`, `CoelestisStatements`, `CoelestisTest` and vendored libraries |
| Mathlib | `v4.37.0-rc2` (commit `0c200c9b`, pinned in `lakefile.toml` and `lake-manifest.json`) | fetched automatically by `lake` (never install Mathlib by hand) |
| git | any | fetching Mathlib and inspecting repository history |
| Python | **3.11 or later** (standard library only, uses `tomllib`) | catalogue checker, knowledge graph, census, star-map export and comparator driver |
| Disk | **76–90 GiB** free for a full local Lean build | one populated `.lake/` on macOS measured ~76 GiB (varies with targets and IR cache) |
| bubblewrap (`bwrap`) | Linux only | sandboxed `lake comparator` admission (installed automatically in CI) |

Nothing else is required to browse the star map: `site/` is static HTML/CSS/JS and needs only a browser plus `python3 scripts/serve_site.py --port 8731` for local viewing. Optional compressed static packaging (`scripts/build_pages.sh`) also uses `cwebp`; see the [star map guide](../site/README.md).

## First setup

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh   # once per machine; see the elan README
git clone https://github.com/sherrylixuecheng/atlas-coelestis.git && cd atlas-coelestis
scripts/doctor.sh
lake exe cache get                        # download prebuilt Mathlib; skips hours of compiling
lake build && lake build CoelestisShared  # default targets + shared contract definitions
```

The first `lake build` compiles the imported `vendor/` libraries from source and can take hours on a laptop; subsequent builds are incremental. If Mathlib itself begins compiling from source, stop the build and rerun `lake exe cache get`.

## Managing `.lake/` disk usage (`*.setup.json`)

Generated `*.setup.json` files under `.lake/build/ir` can occupy ~53 GiB in a populated workspace. Measure, compress or restore them with `scripts/lean_setup_cache.py`:

```bash
python3 scripts/lean_setup_cache.py             # report current size
python3 scripts/lean_setup_cache.py --compress  # gzip setup files in place, keeping .olean files
python3 scripts/lean_setup_cache.py --restore   # expand archives before tools that read IR setup files directly
```

The [shared Lean runner](../skills/atlas-lean/scripts/lean_slot.sh) uses the [admission policy](../skills/atlas-lean/scripts/slot_admission.py) for concurrency and background reservations. Critical memory pressure lowers the limit for new jobs. Running and legacy jobs still count until they exit.

Close Lean editors and stop all builds before `--compress` or `--restore`. Both modes reserve all **eight** lock directories for cache maintenance (`~/.cache/atlas-coelestis/lean-slots/slot1..slot8`); do not run standalone Lake commands while conversion is in progress. Lake regenerates setup files as needed on subsequent compiles; rerunning `--compress` verifies the new archive before replacing an older one, and `--restore` skips files already regenerated.

## Checks and their requirements

| Command | Needs | What it checks and side effects |
|---|---|---|
| `python3 scripts/check_catalog.py` | Python 3.11+ | Read-only validation of catalogue schema, references, theory links and proposition anchors |
| `bash scripts/check.sh` | Python 3.11+ | Runs catalogue/review/receipt checks **and regenerates tracked files** (`site/sky.json`, `README*`, census); inspect `git diff` afterwards and avoid running over concurrent edits |
| `bash scripts/check.sh --lean` | Python, Lean, Linux + `bwrap` | All of the above, plus full `lake build` + `CoelestisShared` (`0` `sorry`, `0` custom `axiom`), `CoelestisStatements`, and sandboxed `lake comparator` on every proved entry |
| `bash scripts/check.sh --lean --no-sandbox` | Python, Lean (macOS / local) | Same Lean and kernel checks, running `lake comparator` without `bwrap` for local diagnostics (does not count as Linux sandbox admission) |

CI (`.github/workflows/ci.yml`) runs the lightweight Python and browser checks on pushes and pull requests. The full Lean build and sandboxed comparator are separate opt-in `workflow_dispatch` inputs; inspect the workflow log to see which jobs ran.

## Upgrading Lean and Mathlib

Lean and Mathlib move together and only as an isolated maintenance task: update `lean-toolchain` and the Mathlib `rev` in `lakefile.toml`, run `lake update mathlib`, rebuild, and record every porting adjustment to third-party code in `vendor/<lib>/PORTING.md` and `catalog/ports/fixes.toml`.

---

<a id="zh"></a>

## 中文说明：依赖要求与环境配置

在仓库根目录运行 `scripts/doctor.sh`，可自动检查下表中的各项环境要求并提示缺失组件。

### 所需组件

| 组件 | 版本要求 | 用途 |
|---|---|---|
| [elan](https://github.com/leanprover/elan) | 近期版本即可 | Lean 版本管理器，自动按 `lean-toolchain` 安装指定版本 |
| Lean | `v4.37.0-rc2`（`lean-toolchain`） | 编译 `Coelestis`、`CoelestisShared`、`CoelestisStatements`、`CoelestisTest` 及所引用的第三方库 |
| Mathlib | `v4.37.0-rc2`（提交 `0c200c9b`，锁定于 `lakefile.toml` 与 `lake-manifest.json`） | 由 `lake` 自动拉取，切勿手动安装 |
| git | 任意版本 | 拉取 Mathlib 依赖及读取仓库历史 |
| Python | **3.11 或更高版本**（仅用标准库，含 `tomllib`） | 目录校验、知识图谱、普查、星图导出与比较器驱动 |
| 磁盘空间 | 完整本地构建建议预留 **76–90 GiB** | 一个已编译的 macOS 工作区 `.lake/` 实测约 76 GiB（随构建目标与 IR 缓存变化） |
| bubblewrap (`bwrap`) | 仅 Linux 需要 | 为 `lake comparator` 提供准入沙箱隔离（CI 自动安装） |

若仅在本地浏览星图，无需安装 Lean：`site/` 为纯静态页面，只需浏览器并在根目录运行 `python3 scripts/serve_site.py --port 8731`。可选静态打包（`scripts/build_pages.sh`）另需 `cwebp`，详见[交互星图指南](../site/README.md#zh)。

### 首次配置

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh   # 每台机器安装一次
git clone https://github.com/sherrylixuecheng/atlas-coelestis.git && cd atlas-coelestis
scripts/doctor.sh
lake exe cache get                        # 拉取预编译 Mathlib 缓存，省去数小时编译
lake build && lake build CoelestisShared  # 构建默认目标及双树共享定义库
```

首次 `lake build` 需从源码编译引入的 `vendor/` 第三方库，在笔记本电脑上可能耗时数小时；后续均为增量构建。若发现 Mathlib 开始从源码编译，请中断并重新运行 `lake exe cache get`。

### 管理 `.lake/` 磁盘占用（`*.setup.json` 压缩）

在完整构建的工作区中，`.lake/build/ir` 下的 `*.setup.json` 约占 53 GiB。可用 `scripts/lean_setup_cache.py` 统计、原地压缩或恢复：

```bash
python3 scripts/lean_setup_cache.py             # 统计当前占用体积
python3 scripts/lean_setup_cache.py --compress  # 原地转为 gzip 副本并保留已编译的 .olean
python3 scripts/lean_setup_cache.py --restore   # 在调用直接读取 IR setup 文件的工具前解压恢复
```

[Lean 共享调度脚本](../skills/atlas-lean/scripts/lean_slot.sh)按[准入规则](../skills/atlas-lean/scripts/slot_admission.py)限制并发并预留后台槽位。内存压力危急时降低新任务的准入上限。运行中的任务和旧版任务在退出前仍计入总数。

执行 `--compress` 或 `--restore` 前请关闭 Lean 编辑器并停止所有构建任务。两种模式均会锁定缓存维护所需的全部 **8 个**目录（`~/.cache/atlas-coelestis/lean-slots/slot1..slot8`），期间请勿单独启动 Lake。重新编译时 Lake 按需再生 setup 文件；重复运行 `--compress` 会先校验新压缩包再替换旧包，`--restore` 则自动跳过已重新生成的文件。

### 各项核查命令与注意事项

| 命令 | 环境要求 | 检查内容与副作用 |
|---|---|---|
| `python3 scripts/check_catalog.py` | Python 3.11+ | 纯只读检查：验证目录 schema、文献键、理论连线与命题声明锚点 |
| `bash scripts/check.sh` | Python 3.11+ | 运行目录/复核/回执检查，**并重写受跟踪生成文件**（`site/sky.json`、中英文 `README`、普查表）；运行后须检查 `git diff`，多任务并行时切勿随意覆盖 |
| `bash scripts/check.sh --lean` | Python、Lean、Linux + `bwrap` | 上述全部检查 + 完整构建 `Coelestis` 与 `CoelestisShared`（零 `sorry`、零自定义 `axiom`）、构建 `CoelestisStatements` 并对全部已证条目执行沙箱 `lake comparator` |
| `bash scripts/check.sh --lean --no-sandbox` | Python、Lean（macOS / 本地开发） | 执行相同的编译与内核比对，但比较器不进 `bwrap` 沙箱；仅供本地诊断，不能作为 Linux 沙箱准入依据 |

CI（`.github/workflows/ci.yml`）在每次推送与 PR 时默认运行轻量 Python 与浏览器检查；全量 Lean 构建与沙箱比较器需通过 `workflow_dispatch` 显式勾选触发。

### 升级工具链版本

Lean 与 Mathlib 必须同步升级，且作为独立维护任务执行：修改 `lean-toolchain` 与 `lakefile.toml` 中的 Mathlib `rev`，运行 `lake update mathlib` 后重新构建，并将对第三方代码的每处移植适配写入对应 `vendor/<lib>/PORTING.md` 与 `catalog/ports/fixes.toml`。
