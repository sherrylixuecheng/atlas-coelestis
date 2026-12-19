# Archive rehearsal

归档演练

Atlas Coelestis is a work in progress. This is a **local review copy**. The script reads the local Git history and explicitly selected files. It makes no upload, creates no Zenodo record and reserves no DOI.

Atlas Coelestis 仍在建设中。这是**本地审核副本**。脚本读取本地 Git 历史与明确选定的文件，不上传内容、不创建 Zenodo 记录，也不预留 DOI。

## Prepare

准备

From the repository root, choose a fresh output directory (one that does not yet exist) for each run. Python 3.11 and Git suffice for a source selection.

从仓库根目录执行，每次运行选择一个尚不存在的新输出目录。选择源码仅需 Python 3.11 和 Git。

```sh
work=$(mktemp -d)
python3.11 scripts/prepare_archive.py "$work/source"
```

To include the static site, inspect the fresh build before adding it with `--site`.

如需包含静态网站，先检查新构建，再用 `--site` 添加。

```sh
bash scripts/build_pages.sh "$work/web"
python3.11 scripts/prepare_archive.py "$work/illustrated" \
  --site "$work/web"
(cd "$work/illustrated" && shasum -a 256 -c SHA256SUMS)
```

- **source/** — Git HEAD only. Selected project Lean files, catalogue, references, explanations, toolchain and dependency records, project licence and upstream notices. This is a review selection, not a standalone build or verification package: external implementations and verification scripts are omitted, as are `docs/generated/formalchem-blobs.json` and `vendor/FormalChem/formalization.yaml`. It cannot independently verify FormalChem source mappings. Return to the recorded commit in the original repository for a build and mapping checks. Statements and proofs have distinct admission rules in [contribution guide](../CONTRIBUTING.md).
- **attachments/** — The optional site comes from the supplied build directory and may include uncommitted changes. The site allowlist rejects extra paths and symlinks.
- **REVIEW.json** — Inside and beside the ZIP. `source_commit` identifies the files under `source/`. When a site is present, `attachments.site` records its unknown source revision and unverified correspondence to the selected sources. The manifest lists payload paths, sizes and SHA-256 digests. Empty deposit metadata fields are prompts for review. Keep edits in a separate working copy. **SHA256SUMS** checks the ZIP bytes.

归档内容：**source/** 仅取 Git HEAD，包括选定的项目 Lean 文件、目录、参考文献、说明、工具链与依赖记录、项目许可证和上游声明。这是审核选集，不是独立构建或验证包：省略外部实现、验证脚本、`docs/generated/formalchem-blobs.json` 和 `vendor/FormalChem/formalization.yaml`，不能独立验证 FormalChem 来源映射；构建及映射检查应回到原仓库记录的提交。声明和证明的准入规则见[贡献指南](../CONTRIBUTING.md)。**attachments/** 的可选网站取自提供的构建目录，可能包含未提交修改；白名单拒绝额外路径和符号链接。**REVIEW.json** 位于 ZIP 内外，`source_commit` 标识 `source/` 文件；有网站时，`attachments.site` 记录其源码修订未知且与选定源码的对应未经验证。清单列出路径、大小与 SHA-256 摘要，空的发布元数据字段供审核填写；修改保存在单独工作副本中。**SHA256SUMS** 检查 ZIP 字节。

## Before any public deposit

公开存档之前

1. Confirm the scope, resource type, title, description, ordered creators, date of first publication, version and access. Keep software and data separate if their credits or permissions differ. The local checklist includes editorial fields beyond the repository’s required fields. See [Zenodo’s deposit form guide](https://help.zenodo.org/docs/deposit/create-new-upload/) and [publication dates](https://help.zenodo.org/docs/deposit/describe-records/publication-date/).
2. Inspect every file for credentials, private information and correspondence with the intended revision. Verify source attributions and rights for each component, including embedded Lean excerpts, fonts, portraits, diagrams and any third-party media. Preserve applicable licences and notices. Resolve uncertain material before public distribution.
3. Record the build and comparator results actually obtained for the revision. Keep unverified claims, partial imports and missing proofs visible. Add existing related identifiers only after verification. The integrity check makes no scientific assessment.

公开存档前：

1. 确认范围、资源类型、标题、描述、作者顺序、首次发表日期、版本与访问权限。署名或权限不同时将软件与数据分开。本地清单包含仓库必填项以外的编辑字段，参见 [Zenodo 发布表单指南](https://help.zenodo.org/docs/deposit/create-new-upload/)及[发表日期说明](https://help.zenodo.org/docs/deposit/describe-records/publication-date/)。
2. 逐文件检查凭据、私人信息及其与目标修订的对应，核实每项组件的来源署名和权利，包括嵌入的 Lean 摘录、字体、肖像、图示及第三方媒体；保留适用许可证和声明，公开分发前解决不确定材料。
3. 记录该修订实际取得的构建和比较器结果，明确未经验证的主张、部分导入与缺失证明；已有相关标识符须验证后添加。完整性检查不进行科学评价。
