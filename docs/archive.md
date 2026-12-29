# Archive rehearsal · 本地归档演练

<a id="en"></a>
<a id="zh"></a>

<a id="中文说明本地归档演练"></a>
## Preparing a local review bundle
<a id="生成归档副本"></a>

Run from the repository root with Git and Python 3.11+. Use fresh output directories. The script works offline and never uploads files or reserves a DOI.

在仓库根目录使用 Git 和 Python 3.11+。每次指定尚不存在的输出目录。脚本只在本地打包，不上传文件或预留 DOI。

```sh
work=$(mktemp -d)
python3 scripts/prepare_archive.py "$work/source"
(cd "$work/source" && shasum -a 256 -c SHA256SUMS)
```

Optional site attachment · 可选静态站点附件

```sh
bash scripts/build_pages.sh "$work/web"
python3 scripts/prepare_archive.py "$work/illustrated" --site "$work/web"
(cd "$work/illustrated" && shasum -a 256 -c SHA256SUMS)
```

## Package layout
<a id="归档包结构"></a>

| Path · 路径 | Contents | 内容 |
|---|---|---|
| `source/` | Lean sources, catalogue, references, concepts, toolchain and licence notices from Git `HEAD` under the [archive rules](../scripts/prepare_archive.py). Inspect unexpected paths in the commit with `git ls-tree -r --name-only HEAD`. | 从已提交的 `HEAD` 选取 Lean 源码、目录、文献、概念、工具链与许可声明。遇到路径报错请检查提交中的文件名，工作区改名不会改变归档输入。 |
| `attachments/site/` | Optional local build, possibly uncommitted. Unexpected files and symlinks are rejected. | 拒绝白名单外的文件和符号链接。可含未提交的改动。清单将站点的 `source_commit` 记为 `null`，与源码的对应关系为 `unverified`。 |
| `REVIEW.json` | Inside and beside the ZIP. Check `source_commit`, file digests and the unverified site revision. Complete `deposit_review` before release. | ZIP 内外各一份。核对提交号、文件摘要与站点版本，发布前补齐 `deposit_review`。 |
| `SHA256SUMS` | Beside the ZIP only. Verifies the ZIP bytes. | 仅在 ZIP 旁生成，校验压缩包的字节完整性。 |

For a full build or FormalChem verification, check out the recorded commit. The bundle omits upstream Lean sources, verification scripts, `docs/generated/formalchem-blobs.json` and `vendor/FormalChem/formalization.yaml`.

完整编译或复验 FormalChem 映射时，请使用清单所记提交的完整仓库。审核包省略上游 Lean 源码、核验脚本和上述映射文件。

## Pre-deposit checklist (before any public upload)
<a id="正式公开存档前的三项核查"></a>

1. Confirm scope, title, description, resource type, creator order, [publication date](https://help.zenodo.org/docs/deposit/describe-records/publication-date/), version and access. [Separate deposits](https://help.zenodo.org/docs/deposit/create-new-upload/) when software and data have different rights or authors. 核对元数据、作者顺序和访问权限。软件与数据的署名或授权不同时分开存档。
2. Check revisions, private paths, credentials and redistribution rights for every file. 逐项核对版本，排除凭据与私有路径，确认 Lean 摘录、字体、插图和第三方声明的授权。
3. Record builds, sandbox results, partial coverage and outstanding review for the exact commit. 记录该提交的构建、沙箱结果、证明缺口和待审范围。校验和不代表科学审阅。见[发布流程](provenance.md#suggested-zenodo-release-workflow)。
