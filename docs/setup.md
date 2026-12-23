# Requirements and setup

依赖要求与环境配置

`scripts/doctor.sh` checks everything in the first table and prints what is missing.

`scripts/doctor.sh` 检查第一张表中的全部要求，并列出缺失项目。

## What you need

所需组件

| Requirement | Version | Used for |
|---|---|---|
| [elan](https://github.com/leanprover/elan) (Lean version manager) | any recent | installs the Lean toolchain named in `lean-toolchain` |
| Lean | `v4.37.0-rc2`, from `lean-toolchain`; elan picks it up | building `Coelestis`, its tests and the vendored libraries they import |
| Mathlib | `v4.37.0-rc2` (commit `0c200c9b`), pinned in `lakefile.toml` and `lake-manifest.json` | fetched by `lake`; never install it by hand |
| git | any | `lake` fetches Mathlib and its dependencies with git |
| Python | **3.11 or later**, standard library only | catalogue checker, knowledge graph, census, star-map export, comparator driver |
| Disk | about 12 GB free | `.lake/`: the Mathlib cache plus the build of the vendored libraries |
| bubblewrap (`bwrap`) | Linux only | required for sandboxed `lake comparator` admission; CI installs it |

依赖表说明：elan 可用近期版本，负责安装 `lean-toolchain` 指定的 Lean。Lean `v4.37.0-rc2` 构建 Coelestis、测试及其导入的第三方库。Mathlib `v4.37.0-rc2`（提交 `0c200c9b`）锁定于 Lake 配置，由 `lake` 拉取，不要手动安装。git 用于拉取 Mathlib 及依赖。Python 3.11 及以上仅使用标准库，运行目录、知识图谱、普查、星图导出和比较器驱动。约需 12 GB 空闲空间用于 `.lake/` 的 Mathlib 缓存与第三方库构建。Linux 证明准入需要 bubblewrap（`bwrap`）作为比较器沙箱，CI 会安装。

The scripts use no third-party Python packages, so there is nothing to `pip install`.
`requirements.txt` exists only to say so. Python 3.11 is the minimum because the scripts use `tomllib`.

脚本不依赖第三方 Python 包，无需 `pip install`；`requirements.txt` 仅用于说明这一点。脚本使用 `tomllib`，因此最低要求 Python 3.11。

Nothing else is required. The star map in `site/` is static HTML and needs only a browser and,
for local viewing, `python3 scripts/serve_site.py`. See the [star map guide](../site/README.md) for local preview and the optional compressed build, which also uses `cwebp`.

无需其他组件。`site/` 星图是静态 HTML，只需浏览器；本地预览用 `python3 scripts/serve_site.py`。详见[星图指南](../site/README.md)；可选压缩构建还需 `cwebp`。

## First setup

首次配置

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh   # once per machine; see the elan README
git clone <this repository> atlas-coelestis && cd atlas-coelestis
scripts/doctor.sh
lake exe cache get        # prebuilt Mathlib; skips hours of compiling
lake build                # default targets Coelestis, CoelestisTest, CoelestisImports and the vendored modules they import
scripts/check.sh          # catalogue, graph, census, sky.json: seconds
```

The first `lake build` compiles the imported vendored libraries from source and can take hours on a laptop. Later builds
are incremental. If Mathlib starts compiling from source, stop it and run `lake exe cache get` again.

首次 `lake build` 从源码编译所导入的第三方库，在笔记本上可能耗时数小时；后续为增量构建。如果 Mathlib 开始从源码编译，应停止并再次运行 `lake exe cache get`。

## Checks and their requirements

各项检查及其要求

| Command | Needs | Checks |
|---|---|---|
| `scripts/check.sh` | Python | the catalogue schema; theory links (no cycles, no unknown ids); regenerates `site/sky.json`, the census and the library list |
| `scripts/check.sh --lean` | Python, Lean, Linux with `bwrap` | the above, plus a full build with no `sorry` or `axiom`, the statement library, and `lake comparator` on every proved entry |
| `scripts/check.sh --lean --no-sandbox` | Python, Lean | local macOS diagnostics; the comparator runs without its sandbox, so this result is not Linux admission evidence even though statement, axiom and kernel checks run |

检查表说明：`scripts/check.sh` 仅需 Python，检查目录模式与理论连线（无环、无未知编号），并重新生成星图、普查和库列表，因此会改写受跟踪的生成文件，运行后应检查 `git diff`。`--lean` 还需 Lean、Linux 与 `bwrap`，增加无 `sorry`/`axiom` 的完整构建、声明库及每个已证明条目的沙箱比较器检查。macOS 使用 `--lean --no-sandbox`，需要 Python 与 Lean；比较器不在沙箱中运行，该结果只能用于本地诊断，不能作为 Linux 准入证据。

CI (`.github/workflows/ci.yml`) runs lightweight checks on Ubuntu for pushes and pull requests, including `scripts/check.sh`. The full Lean build and sandboxed comparator are separate, opt-in `workflow_dispatch` inputs. A passing ordinary CI run does not mean either heavy check ran; inspect the workflow run for the checks actually performed.

CI（`.github/workflows/ci.yml`）在推送和拉取请求时于 Ubuntu 运行包括 `scripts/check.sh` 的轻量检查。完整 Lean 构建和沙箱比较器分别通过可选 `workflow_dispatch` 输入启动。普通 CI 通过不代表运行过任一重型检查，应查看实际工作流记录。

## Changing versions

升级版本

Lean and Mathlib move together and only as a separate task. Edit `lean-toolchain` and the Mathlib
`rev` in `lakefile.toml`, run `lake update mathlib`, rebuild, and record any changes to vendored code
in its `PORTING.md`.

Lean 与 Mathlib 必须一起升级，并作为独立任务：修改 `lean-toolchain` 与 `lakefile.toml` 中的 Mathlib `rev`，运行 `lake update mathlib` 后重建；第三方代码的每项修改写入对应 `PORTING.md`。
