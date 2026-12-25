# Proof provenance and releases

证明来源与发布

A star records a theory in a specified setting. It may contain several [individually numbered propositions](proposition-candidates/). Its status describes coverage. Its Lean files can have different histories. A local wrapper and the upstream result it calls belong on the same page, with separate credits. The formalization status (how much is covered), the contribution type (what this project did) and the file comparison (whether a file was changed) are recorded separately. The authors of the historical literature, the authors of the Lean code and the curators of the star map are also credited separately.

每颗星记录特定设定下的一项理论，可以包含多个[独立编号命题](proposition-candidates/)。状态描述覆盖程度，Lean 文件可能有不同历史。本地包装及其调用的上游结果应在同一页分别署名。形式化状态、贡献类型和文件是否改动分别记录；历史文献作者、Lean 代码作者与星图编者也分别署名。

<a id="drafts"></a>
## Proof progress

证明进度

- `todo` covers targets still awaiting a local draft or import. It says nothing about whether a problem is open in science.
- `port-pending` records copied upstream files awaiting Atlas verification. Each `port_sources` anchor identifies a vendored `library:Module#theorem`. After verification, review the scope before moving the anchors into `from` and choosing an admitted status.
- `proof-written` lists the specific files in `draft_modules`. Each module needs a statement, proof source and test file. A draft may cover a restricted case. Read its hypotheses before using it. File checks cannot certify a build or a comparator run: even when all three source files exist, the build, comparator and admission record still need checking.
- `proved-partial` points through `crosslist` to at least one numbered result owned by another `proved` entry, or owns its own assembly `module` and `lean` (owner decision 2026-12-24), and covers only the special cases or intermediate results listed there. Only link a result after checking its scientific relevance. Related work alone does not establish coverage. Both local and imported partial entries can list additional unverified work in `draft_modules`. A module can also contain declarations already admitted under separate proposition IDs alongside work that is still pending; check each declaration and its verification record rather than treating the whole file as either admitted or unverified. These references do not change the admitted scope.
- All four statuses count as pending in the README. None satisfies a full prerequisite. Credit stays on the proof owner. Human review is separate.

- `todo`：尚待本地草稿或导入，不表示科学上是否为开放问题。
- `port-pending`：已复制上游文件，等待 Atlas 验证。每个 `port_sources` 锚点定位第三方 `library:Module#theorem`；验证后先审核范围，再移入 `from` 并选择准入状态。
- `proof-written`：`draft_modules` 列出具体文件；每个模块需有声明、证明源码和测试。草稿可仅覆盖受限情形，使用前阅读假设。三个文件齐全也不能证明构建、比较器和准入记录已通过。
- `proved-partial`：通过 `crosslist` 指向其他 `proved` 条目拥有的至少一项编号结果，或自身拥有汇编模块（`module` 与 `lean`，所有者 2026-12-24 决定），仅覆盖所列特例或中间结果。先核实科学相关性再连线，相关工作本身不表示覆盖。本地及导入的部分覆盖条目均可在 `draft_modules` 列出额外未验证工作。同一模块可混有已准入命题和待办声明，应逐声明核对验证记录；这些引用不改变准入范围。
- 四种状态在首页均计为待办，均不满足完整先决条件。署名留在证明所有者条目，人工审核另行记录。

## Citation roles

引用角色

[Seven citation roles](../literature/README.md) distinguish original statements, proofs, models, derivations, conjectures, background and formalizations. A role belongs to a theory–work link, optionally narrowed to numbered propositions, so the same work can play different roles for different theories. The role explains why the entry cites the work. For a publication of formalization results, also record the Lean source in `from` or the local author in `by`. Source code attribution and human review remain independent: a role does not replace `reviewed`.

[七种引用角色](../literature/README.md)区分原始陈述、证明、模型、推导、猜想、背景和形式化。角色属于理论与文献之间的连线，可进一步限定子命题；同一文献可对不同理论承担不同角色，用于解释引用理由。发表形式化结果时，还应在 `from` 记录 Lean 来源或在 `by` 记录本地作者。源码署名与人工审核独立，引用角色不能替代 `reviewed`。

<a id="extensions"></a>
## ✦ Imported & extended

导入与扩展

A port can make an existing proof compile; port fixes are recorded with `fixed_by`. A scientific extension adds a conclusion that can be checked on its own. In [PL-02](../catalog/45_Plasma.toml), Stoodfast supplies the linear electrolyte response and planar screening result. [PL-24](../Coelestis/Plasma/DebyeYukawa.lean) connects the response to the three-dimensional Yukawa potential and proves radial uniqueness with prescribed flux and decay. This still leaves the nonlinear problem open within Atlas.

移植使已有证明能编译，用 `fixed_by` 记录兼容性修复；科学扩展增加可独立检查的结论。[PL-02](../catalog/45_Plasma.toml) 中 Stoodfast 提供线性电解质响应和平面屏蔽，[PL-24](../Coelestis/Plasma/DebyeYukawa.lean) 将响应连接到三维 Yukawa 势，并在指定通量与衰减下证明径向唯一性。Atlas 内的非线性问题仍未解决。

| Field | Rule |
|---|---|
| `status = "imported-improved"` | Retain `from` and active upstream proofs, keeping the original library, version and numbering. |
| `coverage` | `partial` or `full` for the combined stated scope, judged against the scope the original entry states. Human review is recorded separately. |
| `extensions` | A nonempty, distinct subset of `crosslist` identifying active `direct` or `derived` Atlas proofs. Select only substantive added proofs; ordinary links, compatibility fixes and wrappers do not count. |
| `by` | Credit the local proof on its owning `proved` entry. The model credit does not replace the upstream authors. |

字段规则：`status = "imported-improved"` 保留 `from` 与有效上游证明，保留原库、版本和编号。`coverage` 按原条目的陈述范围判断联合结果为 `partial` 或 `full`，人工审核另记。`extensions` 是 `crosslist` 的非空且无重复子集，只标识有效的 `direct` 或 `derived` Atlas 实质新增证明，普通连线、兼容性修复和包装不计。`by` 在所属 `proved` 条目署名本地证明作者，模型署名不替代上游作者。

An extension is counted once under its own proposition ID, even when several entries cite it. It creates no implicit prerequisite edge. The README counts extended imports within all imports and reports distinct extension IDs separately.

扩展按自己的命题编号只计一次，即使多个条目引用；它不自动产生先决条件边。首页将扩展导入计入全部导入，同时另报不同扩展编号数。

## Statements with local extensions

带本地扩展的上游声明

`imported-statement-extended` retains the upstream declarations and their sources.
Its `extensions` identify separately owned local proofs of additional results.
The category does not establish the upstream conjecture. Record `coverage` as
`partial` unless the stated scope has actually been proved. The local owner
records its model in `by` and is checked by the comparator.

`imported-statement-extended` 保留上游声明与来源，`extensions` 标识由独立条目拥有的本地新增证明。此类别不证明上游猜想；除非已证明完整陈述范围，否则 `coverage` 应为 `partial`。本地所有者在 `by` 记录模型并接受比较器检查。

## Local declarations

本地声明

The folio credits each source separately: local proofs, upstream libraries and port fixes.

详情页分别署名本地证明、上游库和移植修复。表中示例依次是 GPT-6.2 Sol medium 本地证明、从 lean_dft 导入，以及从 PhotoLean 导入并由 Claude Opus 5.5 medium 修复。

| Example | Credit |
|---|---|
| Local declaration | Proved by GPT-6.2 Sol medium |
| Upstream source | Imported from lean_dft |
| Ported file | Imported from PhotoLean and fixed by Claude Opus 5.5 medium |

Proof authors are restricted to Claude Opus 5.5 medium and GPT-6.2 Sol medium. Other models may contribute non-proof code. Existing proof records outside this policy remain accurately attributed until an independent replacement passes verification.

证明作者限 Claude Opus 5.5 medium 和 GPT-6.2 Sol medium，其他模型可贡献非证明代码。不符合现行模型政策的既有记录保留准确署名，直到独立替换证明通过验证。

`by` identifies the local proof author. Historical Claude Opus 5.5 credits use the project's “medium” label by convention. Older records do not always preserve the effort setting. [Port credits](../catalog/ports/fixes.toml) map exact vendor-relative paths to `fixed_by`; a file known to be changed whose fixing model cannot be confirmed is credited to `Claude Opus 5.5 medium` (owner direction 2026-12-23). Check each library's PORTING.md for what changed. A fix may affect only compatibility elsewhere in that file, so a changed file does not mean every theorem in it was modified. An absent credit does not establish byte identity. Claims, re-verification and human review do not change authorship credit.

`by` 标识本地证明作者。历史 Claude Opus 5.5 记录按项目惯例使用 medium 标签，较旧记录并不总保留实际推理强度。[移植署名](../catalog/ports/fixes.toml) 用相对 vendor 的准确路径映射 `fixed_by`；已知有修改但无法确认修复模型时记为 `Claude Opus 5.5 medium`（项目负责人 2026-12-23 决定）。修改内容见各库 PORTING.md。兼容性修复可能只影响文件其他部分，文件改动不表示每条定理都被修改；缺少署名也不证明字节一致。认领、复验与人工审核不改变作者署名。

| Catalogue field | Meaning |
|---|---|
| `status = "proved"` | A local proof declaration, including wrappers. It may call the same result already proved upstream. |
| `contribution = "direct"` | A direct proof developed here, without a claim to mathematical priority. |
| `derived` | Derives a further result from earlier formalizations. |
| `wrapper` | Restates or adapts an existing proof, converting definitions, interfaces or wording. |
| `prior-project` | Carries over a proof from earlier work. |

目录字段说明：`status = "proved"` 是本地证明声明（包括包装），可以调用上游已证明的同一结果。`contribution = "direct"` 是本项目开发的直接证明，不主张数学优先权；`derived` 从已有形式化推导新结果；`wrapper` 通过定义、接口或表述转换重述或适配既有证明；`prior-project` 沿用早期项目证明。

Record the attribution in `by` and the upstream entry in `from` where applicable. Missing contribution metadata is displayed as unclassified. Imported coverage can be complete for the stated scope, partial, or statement-only. A repository link alone conveys no evidence of a local build.

在 `by` 记录署名，适用时在 `from` 记录上游条目。缺少贡献元数据时显示为未分类。导入对陈述范围可为完整、部分或仅声明。仓库链接本身不提供本地构建证据。

- [QM-02](../Coelestis/QuantumFoundations/Variational.lean) proves that two definitions of ground energy agree. The variational bound and attainment come from [FormalChem](../vendor/FormalChem/ChemPaperLib/QuantumChemistry/VariationalPrinciple.lean), specifically `rayleigh_ge_groundEnergy` and `groundEnergy_attained`.
- EM-02's proof, from MAS_QAS project E task T4, was previously held back (git `fa55326`) and has since been provisionally reinstated. Statement review and the sandboxed comparator remain pending.

[QM-02](../Coelestis/QuantumFoundations/Variational.lean) 证明两种基态能定义相同；变分界及取到最小值来自 [FormalChem](../vendor/FormalChem/ChemPaperLib/QuantumChemistry/VariationalPrinciple.lean) 的 `rayleigh_ge_groundEnergy` 和 `groundEnergy_attained`。EM-02 来自 MAS_QAS 项目 E 的 T4，曾暂缓（git `fa55326`），现已暂时恢复；声明审核和沙箱比较器仍待完成。

Port credits are separate from local proof authorship. GPT-6.1 Sol medium adapted FermionicLean dependencies and GPT-6 Luna high adapted LocalityLean dependencies. The selected theorems retain their upstream attribution.

移植署名独立于本地证明作者。GPT-6.1 Sol medium 适配 FermionicLean 依赖，GPT-6 Luna high 适配 LocalityLean 依赖；所选定理保留上游署名。

## File comparison

文件比较

The reader shows a local copy and the pinned upstream link where both exist. The upstream [FormalChem tree](https://api.github.com/repos/FormalChem/FormalChem/git/trees/6a2891c97fc0e9b5d9a153b64e7c3cad4e5c516d?recursive=1) supplies the Git blob IDs in [formalchem-blobs.json](generated/formalchem-blobs.json). The exporter checks each local Lean file against its path and exact bytes. When updating the pin, refresh the manifest from the complete, untruncated tree and review [porting notes](../vendor/FormalChem/PORTING.md). The reader lists each file separately for a multi-file source.

两者均存在时，阅读器展示本地副本及固定上游链接。[FormalChem 树](https://api.github.com/repos/FormalChem/FormalChem/git/trees/6a2891c97fc0e9b5d9a153b64e7c3cad4e5c516d?recursive=1) 提供 [formalchem-blobs.json](generated/formalchem-blobs.json) 的 Git blob ID；导出器核对各本地 Lean 文件的路径和精确字节。升级固定版本时，从完整未截断的树刷新清单并审核[移植说明](../vendor/FormalChem/PORTING.md)。多文件来源逐文件展示。

“Unchanged copy” means only that the local Lean file is byte-identical to the pinned upstream content. A directory source in which any file changed is marked “Locally modified”, and the state of each file can be viewed in the listing. A file that could not be compared is marked as pending. Libraries with only an upstream link (such as lean_dft) do not count as locally archived. See [import notes](imports.md).

“Unchanged copy” 仅表示本地 Lean 文件与固定上游内容字节相同。目录来源只要一个文件改变就标为 “Locally modified”，可在清单逐文件查看；无法比较则标待核。仅有上游链接的库（如 lean_dft）不计为本地归档。见[导入说明](imports.md)。

## Suggested Zenodo release

建议的 Zenodo 发布流程

1. Freeze a reviewed revision. Include the Lean sources, reviewed statements, tests, catalogue and bibliography, scripts, `lean-toolchain`, Lake configuration and `lake-manifest.json`. Record the exact commit and which checks passed.
2. Keep vendored code under its original path, with its licences, notices, citations and modification history. Include the file comparison manifest. List link-only dependencies by repository and commit. Do not count third-party proofs as new results of this project.
3. Regenerate the star map and source reader together. Include the map as a companion to the Lean sources. The browser bundle alone cannot rebuild the project. Before release, recheck the build, statement tests and comparator in a clean environment, and record dependencies that still need network access.
4. Use [Zenodo versions](https://help.zenodo.org/docs/deposit/manage-versions/) for successive snapshots. Cite the specific version DOI with the theorem ID, Lean declaration and source path. Publish later updates as new versions.

`scripts/build_pages.sh` permits local previews from a worktree with concurrent
edits. Set `ATLAS_RELEASE_SNAPSHOT=1` for a release build. It then requires a
clean worktree and no untracked files before creating output. `scripts/prepare_archive.py`
always archives source files from `HEAD`; a site directory supplied with
`--site` remains explicitly `unverified` unless its correspondence is reviewed.
A successful local preview therefore does not identify the preview as the
committed release snapshot.

建议 Zenodo 发布步骤：

1. 冻结经审核修订，包含 Lean 源码、已审核声明、测试、目录与文献、脚本、`lean-toolchain`、Lake 配置及 `lake-manifest.json`，记录准确提交和实际通过的检查。
2. 第三方代码保留原路径、许可证、声明、引用及修改历史，包含文件比较清单；仅链接依赖列出仓库与提交，不将第三方证明计为本项目新结果。
3. 同时重新生成星图与源码阅读器，把星图作为 Lean 源码附件；浏览器包本身不能重建项目。发布前在干净环境复核构建、声明测试和比较器，记录仍需联网的依赖。
4. 连续快照使用 [Zenodo 版本](https://help.zenodo.org/docs/deposit/manage-versions/)，引用具体版本 DOI 及理论编号、Lean 声明和源码路径，后续更新发布为新版本。

## Linux sandbox receipts

Linux 沙箱回执

The versioned [verification ledger](../catalog/verification/linux.json) associates
each theory ID with the exact Lean modules and declarations checked by Lake.
Keep the original JSON receipts in private storage under `build/verification/`.
Only import receipts collected from trusted Linux runners. A checksum links
the public record to the original bytes, but cannot authenticate a runner.

版本化[验证台账](../catalog/verification/linux.json) 将理论编号关联到 Lake 检查的精确模块与声明。原始 JSON 回执保存在私有 `build/verification/`。仅导入可信 Linux runner 的回执；校验值可连接公开记录与原始字节，但不能认证 runner。

Run `python3 scripts/sandbox_receipts.py <accepted-receipt.json> ...` with the
selected receipts. Then run `python3 scripts/export_sky.py` and include the
ledger and regenerated site data with the proofs in Git. Running the importer
without arguments checks the ledger offline. The lightweight checks also run
this validation. Neither operation runs Lean.

用选定回执运行 `python3 scripts/sandbox_receipts.py <accepted-receipt.json> ...`，再运行 `python3 scripts/export_sky.py`，将台账、重生成网站数据和证明一并纳入 Git。无参数运行导入器只做离线台账检查，轻量检查也执行该验证；两者都不运行 Lean。

The public record retains the input bundle and receipt hashes, direct source
and configuration hashes, permitted axioms, declaration names, UTC timestamp,
sandbox flag, comparator steps and default kernel verdict. It omits build logs,
account information and job paths. A changed proof, statement, target list,
toolchain, `lake-manifest.json` or `lakefile.toml` invalidates the match. The
Lakefile is part of the comparator input because it defines the target and
imports. A change to a transitive dependency
requires a new run to claim verification of the new bundle. This historical
record does not confer human scientific review or replace the CI admission gate.


公开记录保留输入包及回执哈希、直接源码与配置哈希、允许公理、声明名、UTC 时间、沙箱标志、比较器步骤及默认内核结论；省略构建日志、账户信息和任务路径。证明、声明、目标列表、工具链、`lake-manifest.json` 或 `lakefile.toml` 改变后匹配失效。Lakefile 属于比较器输入，因为它定义目标和导入。传递依赖改变后，若要声称新输入包已验证必须重跑。历史记录不代表人工科学审核，也不替代 CI 准入门槛。
