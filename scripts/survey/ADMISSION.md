# Importing upstream Lean proofs

[中文](#zh) · [English](#en)

<a id="en"></a>

`admit.py` is a Python 3.11+ command. It needs Git, authenticated GitHub CLI,
and Atlas's pinned Lean/Lake environment. The Python code uses the standard
library. Run from the repository root with `python3`, `lake` and `lean` on PATH.

## Batch admission workflow

Start from [screen-merged.csv](../../census/survey/screen-merged.csv). It is a continuously
updated screening ledger, not a count of admitted proofs. One repository can have several
rows; handle them together by normalized GitHub repository name. Check the current
catalogue, the source libraries, existing claims and sessions in progress. Each subagent
takes 5 libraries. Before claiming, check `build/admission-claims/` and create the claim
directory atomically to avoid duplicate local claims.
Claims are valid only for sessions that share this workspace and follow this convention.
Record the repository, session and state, and keep them until the merge is finished.
Do not overwrite other sessions' changes.

`build/admission-prep/` paths in the screening ledger point to temporary investigation material inside the workspace; `build/` is not published with the repository. They only mark where something was checked on this machine and should not be treated as evidence accessible to public readers. Public citations should use pinned commits, upstream links and the source and licence records kept in the repository.

### Select by proposition

Choose the scientific propositions first, then locate the Lean modules that contain their
declarations. A recipe's `modules` lists only these modules and the modules they import
directly or indirectly that actually need copying, ordered with dependencies first. Reuse
existing dependencies such as Mathlib directly.
Do not copy whole repositories, and do not add a Lake dependency on an entire upstream
project just to admit a result. Keep the attribution and original file header of every
source file, together with LICENSE, NOTICE and similar notices. Manual ports likewise record
each file's original path, pinned commit and local changes. If files from the same source
already exist, reuse the existing source ID, and check the version before adding files by hand.

Look in Atlas, Mathlib and already vendored dependencies first. If a dependency listed in the
recipe matches a local module in both path and file content, the tool reuses the existing
file, records both sources in `PORTING.md`, and builds that dependency before verification.
If the target module already exists, go back to the original source to register the
propositions. Stop and check when the same name has different content or there are several
candidates. Substituting a different path or a different definition requires separately
verifying hypotheses, types and conclusions, recording the adaptation and rebuilding.
Do not rewrite a third-party proof on the basis of a matching name alone.

`admit.py` starts at the modules named by the selected propositions. It follows ordinary
single-line Lean header imports within the recipe, rejects unrelated or unresolved modules,
and records selected files and dependencies separately in PORTING.md. Only selected modules
go into a new entry such as `CoelestisImports/Admissions/QM_42.lean` for QM-42.
Use the same layout for manual admissions. Keep the shared `CoelestisImports.lean`
stable while builds run. The existing Lake glob compiles each entry independently.
A local Lake target groups the copied files for building. Catalogue and Lake
configuration edits still require a fresh proposal if their inputs change.
Unusual import syntax needs inspection. Lean verification still checks dependency resolution.
When upstream declarations conflict, isolate the affected imports in a separate
`CoelestisImports/<Group>.lean` file and run `lake build CoelestisImports` to check all
groups. Include transitive consumers of the conflicting declarations in that group.
An import path establishes a file dependency, not logical necessity for every theorem in it.

### Workspace audit

Run `python3.11 scripts/check_vendor_imports.py --report build/vendor-imports.tsv`
with the pinned Lean toolchain on PATH. This also runs in `scripts/check.sh --lean`.
The audit parses headers without executing vendored code. It rejects duplicate imports,
unreferenced files, modules reachable only through the import root, and redundant
direct imports that are not catalogue anchors.
A `lake-only` module supports an explicit library target outside the catalogue and
local and site reference closure. The audit includes concordance and metamorphosis sources. Inspect that target, its provenance and downstream uses before
considering removal. The report is not a list of files to delete.
Append `--lake-review build/lake-review.tsv` to see direct users, the extra closure
for each module (including itself), and candidate public theorem and lemma locations.
Closures overlap. Inspect definitions, instances and umbrella imports even on rows
with no theorem names.

### Screening and status

- Only concrete scientific results in physics, chemistry and materials science. Exclude pure
  mathematics, general-purpose tools, forks, and projects with only programs or unproved
  `Prop`s. A name or README does not establish scientific content.
- Prefer pinning the commit of a formal GitHub Release, and check the licence, third-party
  notices, source and dependencies. An author's version tag cited directly by the paper may
  serve as the version basis for a manual selection. Record the tag, the full commit, the
  corresponding paper and the GitHub Release status, check the licence scope of each selected
  file one by one, and complete the same verification.
  A Zenodo version archive published by the author may also be used for a manual selection,
  but verify the link between the author and the repository, the version DOI, and that the
  licence covers the selected sources, and compare each file against the pinned GitHub commit.
  Record the archive checksums and the comparison result, and do not label a Zenodo archive
  as a GitHub Release.
  When there is no traceable version, the licence is unclear, proofs are missing or the code
  cannot be verified safely, record the reason for deferral and do not count it as admitted.
- `hold-insufficient-evidence` is for a deferral with a real evidence gap; state what is missing.
  `exclude-no-physical-lean-result` is for projects with no relevant proof.
  `review-possible-overlap` is for projects where a potential duplicate or relation has been
  found and needs a decision; distinguish clearly between awaiting verification and verified,
  awaiting merge. Results that qualify and have no conflict continue to verification and admission.
- `admitted-selected` means the selected declarations have been merged. When `merge_screen.py`
  is rerun, these four manual screening outcomes are kept per repository and field, and the
  admission mapping is recomputed from the current catalogue and source tables.
- For each proposition, check the definitions, hypotheses, conclusion, version and how it
  differs from existing theories. Reuse identical declarations. For special cases,
  generalizations and prerequisite relations, record the evidence first and hand it to
  GPT-6.2 Sol medium for a single merge.
  Do not infer proposition dependencies from names, and do not take permanent IDs in advance.
- Use the selected Lean theorem as the entry point and import only the definitions, lemmas
  and transitive dependencies that the declaration needs. Do not bring in unrelated modules
  because they belong to the same upstream repository. Imports confirmed unused by
  compilation may be removed; record the porting changes, keep the licence, and recheck the
  axioms of the target declaration. Where needed, keep a coarser upstream file to satisfy
  Lean module dependencies, and note the declarations in it that were not selected.

### Verification, writing and handoff

Follow the three steps below. After reviewing the source, compile the target and its
dependencies in a suitably isolated environment and check the target's `#print axioms`;
only `propext`, `Classical.choice` and `Quot.sound` are accepted.
Do not run upstream scripts directly. Toolchain ports must record per-file changes and the
model that actually made them. Unchanged imports keep the upstream source and do not fill in
a proof author for this project. Pre-review does not replace human scientific review.

At the end of each batch, update all rows for that repository in the CSV, keeping the
original evidence and existing mappings, and state the pinned version, scientific scope,
verification result and remaining issues. After admission, fill in `atlas_import`,
`library_ids`, `theory_ids` and `proposition_ids`, and leave other sessions' rows and fields
unchanged. Hand the replayable recipes, logs and deduplication suggestions to the merger.
When merging, re-read the shared files, check IDs and dependencies, then update the catalogue,
import entries, source records and pre-review records.
Run the catalogue, proposition history and relevant build checks. While work runs in
parallel, do not generate the shared proof snapshot and do not commit on your own.

At the end of each batch, run `python3.11 scripts/survey/merge_screen.py` and check the
[exported Lean libraries](../../census/survey/used-libraries.csv) against the pinned commits.
The original repository, licence and version are maintained in the source register, and
search evidence in the per-field tables. Used libraries with no search record are added to
the merged list automatically. See the [export notes](../../census/survey/README.md) for the
fields. Do not edit the exported files directly.

## Select a physical result

Start from `screen.csv` or a local declaration selection from the [public repository sweep](README-sweep.md).
Compare each row against the original Lean declarations, hypotheses and definitions, then
check the catalogue, imported modules and existing propositions. Theories with the same name
may use different models or normalizations. List as candidates only results that directly
concern physics, chemistry or materials science. Pure mathematics, general-purpose tools and
scientific claims supported only by a repository title are out of scope.

The shortlist is for discovery. Check the release commit separately from
the default branch. Choose explicit, permanent theory and proposition IDs.
Keep an existing `todo` ID only if its exact name and setting match. A new ID
in a recipe does not reserve it. Leave the model author field empty for
unchanged upstream work. Scientific pre-review notes are not human approval.

## Three steps

1. **Prepare**. Copy [blasius.toml](blasius.toml) as a template for a new result or
   [ising.toml](ising.toml) for a replay. The Blasius example concerns
   existence and uniqueness on a half-line under coefficient-one scaling.
   Both examples now replay existing entries. Use a fresh ID and recheck the current catalogue for new work.
   FL-23 asks for a similarity reduction with a different scaling.

   ```sh
   python3 scripts/survey/admit.py scripts/survey/blasius.toml
   ```

   Inspect the downloaded files, licence and `proposal.patch` under the printed
   `build/imports/<library>/<digest>/` path. No upstream program runs in this step.
   The patch includes catalogue entries, original files, PORTING.md, library
   registration, Lake imports, review notes, and import documentation.
   For a first import, give every proposition an explicit role, assumptions,
   conclusion, scope limits and title assessment. Do not use a title assessment
   to record human review.

2. **Verify**. Only after inspecting the code, use the final 64-character
   path component as DIGEST. Lean elaboration can execute macros. A temporary
   directory is not a security sandbox. Use an isolated environment for
   unfamiliar sources. Verification uses the staged files without refetching
   them. It compiles modules in the given order with the local toolchain,
   checks the named declarations with `#print axioms` and writes `axioms.txt`.
   Only propext, Classical.choice and Quot.sound are accepted. No upstream
   lakefile, scripts or workflows are run.

   ```sh
   python3 scripts/survey/admit.py scripts/survey/blasius.toml --verify DIGEST
   ```

3. **Apply**. After reviewing the exact diff, add `--apply` to step 2.
   The script rechecks the digest, recompiles, recomputes the patch and uses
   `git apply` without staging or committing. Conflicts require a fresh proposal.
   It runs the library and import-root builds, proposition history and
   `scripts/check.sh`. Integration failures leave the applied changes in the
   worktree for inspection. Check the reported result before committing.
   No proof snapshot is generated. A matching vendored recipe is a read-only replay.

## A previously unlisted repository

Add this table to the recipe, replacing the illustrative values. Specify the
full upstream commit ID (40 or 64 hexadecimal characters) at the top of the recipe. Forks are excluded. Use an exact public
GitHub URL. The pinned root LICENSE and lean-toolchain must match the record.
List any additional root attribution files in a top-level `notices` array.

```toml
[upstream]
repo = "https://github.com/OWNER/REPOSITORY"
license = "Apache-2.0"
pin = "v4.36.0"
```

For a registered reference library the commit must agree with the pinned
release audit under `census/survey/`. For an unlisted repository the patch adds
a raw source record. The selected module checks do not certify the whole release.
Only unchanged MIT or Apache-2.0 imports are supported. Module paths are
relative to the repository root unless registered in `check_catalog.upstream_path`
(e.g. HubbardMoments uses `lean/` for modules and the toolchain file). Supply all local dependencies before their consumers. When a module
requires porting, a nonstandard source root, multiple package licences, or a
change to an existing proof, follow [the manual import process](../../docs/imports.md).
Record any adaptations and their actual author separately. The script does
not adjudicate novelty, physical validity, or legal compatibility.

Run offline tests with `python3 -m unittest discover -s tests -p test_admit.py`.


## Selected imports and open dependencies

| Catalogue | Selected scope | Replayable recipe |
|---|---|---|
| FL-26 | Existence and uniqueness for the Blasius boundary value problem on a half-line | [BlasiusWeyl](blasius.toml) |
| BC-13 | Wyman linkage integral. The steady-state diffusion formula from the same source is already covered by CE-06.5 | [Chemlib](chemlib-wyman.toml) |
| CD-26 | Fourth-order spectral moments of the projected Hubbard model on a finite square torus | [HubbardMoments](hubbard.toml) |
| KN-15 | Four positive steady states and their linear stability for a specified seven-reaction network | [ZeroOneCRNT](zeroone-crnt.toml) |
| EA-26 | One-sided instability of a constant-load phase-field model along a specific cosine perturbation | [LeanPF](leanpf.toml) |
| EA-27 | Crack speed and threshold for a harmonic elastic continuum rod. The parameter special case of the discrete chain is not yet imported | [LatticeFracture](fracture.toml) |

The table lists selected declarations only. Replaying a recipe checks the pinned files and
catalogue mapping. It does not indicate human scientific approval or whole-library coverage.
[EA-25](leansolid.toml) records both the abstract weak-solution result
and the C¹ boundary version with geometric surface tractions. The LeanSolid sources are
unchanged. Its [PDEAtlas](../../vendor/BettiPDE/PORTING.md) and
[SymLean](../../vendor/BettiCAS/PORTING.md) dependencies are vendored separately.
The recipe selects the LeanSolid files only. To verify the complete port locally,
run `lake build LeanSolid CoelestisImports` with the dependency sources present.

[DF-23](formalchem-pde.toml) selects the continuum stability estimate and a separate
criterion for vanishing of the two-state seminorm. The second declaration assumes
a fixed spin component is nonzero almost everywhere for at least one state.
See the [three dependency ports](../../vendor/FormalChemPDE/PORTING.md). Neither selected
declaration was edited. Build the selection with `lake build FormalChemPDE CoelestisImports`.

**Manual ports.** [CD-27](fermionic.toml) records upstream declarations. Its
dependencies required proof adaptations, so this recipe cannot replay the entire port
through the unchanged-source workflow. See the exact edits for
[FermionicLean](../../vendor/FermionicLean/PORTING.md). QI-06 was also ported by hand; its
edits are listed in [LocalityLean](../../vendor/LocalityLean/PORTING.md). It also uses
modules from LinearAQFT, LocalAlgebrasLean and BosonicLean. The added BosonicLean module has identical bytes at both pins.

---

<a id="zh"></a>

## 中文说明：导入上游 Lean 证明

`admit.py` 要求 Python 3.11+、Git、已认证的 GitHub CLI 以及 Atlas 固定的 Lean/Lake 环境。Python 代码只用标准库。在仓库根目录运行，PATH 须包含 `python3`、`lake`、`lean`。

### 批量入库流程

从 [screen-merged.csv](../../census/survey/screen-merged.csv)开始。这是持续更新的筛选台账，不是已入库证明数量。同一仓库可有多行，按归一化 GitHub 仓库名一起处理。核查当前目录、来源库、已有认领及进行中的会话。每个子代理负责五个库；认领前检查 `build/admission-claims/`，原子创建认领目录，避免本地重复。认领仅适用于共享工作区且遵守此约定的会话。登记仓库、会话、状态并保留至合并完成。不得覆盖其他会话的修改。

筛选台账中的 `build/admission-prep/` 路径是本工作区的临时调查材料；`build/` 不随仓库发布。这些路径仅说明本机检查位置，不是公众可访问的证据。公开引用须使用固定提交、上游链接以及仓库保留的来源与许可记录。

### 按命题选择

先选择科学命题，再定位包含声明的 Lean 模块。配方的 `modules` 只列这些模块及确需复制的直接、间接依赖，按依赖在前排序。直接复用 Mathlib 等已有依赖。不得复制整个仓库，也不得仅为导入一个结果而添加整个上游项目的 Lake 依赖。保留每份源码的署名和原始文件头，以及 LICENSE、NOTICE 等声明。手工移植同样逐文件记录原始路径、固定提交和本地修改。已有同源文件时复用来源 ID，手动添加前核查版本。

先查 Atlas、Mathlib 和已引入依赖。配方依赖若与本地模块路径、内容均一致，工具复用该文件，在 `PORTING.md` 记录双方来源，并在验证前构建依赖。目标模块若已存在，应回到原始来源登记命题。同名异内容或存在多个候选时停止并核查。替换路径或定义须单独验证假设、类型及结论，记录适配并重新构建。不得仅凭名称相同重写第三方证明。

`admit.py` 从所选命题指定的模块出发，跟踪配方内普通单行 Lean 文件头导入，拒绝无关或未解析模块，在 PORTING.md 分列选定文件和依赖。新入口如 `CoelestisImports/Admissions/QM_42.lean` 只导入选定模块。手工入库采用相同布局。构建期间保持共享 `CoelestisImports.lean` 稳定，现有 Lake glob 独立编译各入口。本地 Lake 目标组织复制文件的构建。目录及 Lake 配置输入变化后仍须重新提出方案。不常见导入语法需审查，Lean 验证继续检查依赖解析。上游声明冲突时，把受影响导入隔离到独立 `CoelestisImports/<Group>.lean`，运行 `lake build CoelestisImports` 检查各组；冲突声明的传递消费者也须放入该组。导入路径建立文件依赖，不代表文件中每个定理都逻辑必需。

### 工作区审计

固定 Lean 工具链在 PATH 时，运行 `python3.11 scripts/check_vendor_imports.py --report build/vendor-imports.tsv`；`scripts/check.sh --lean` 也执行此检查。审计只解析文件头，不执行第三方代码，拒绝重复导入、无引用文件、仅经导入根可达的模块，以及并非目录锚点的冗余直接导入。

`lake-only` 模块支持不在目录及本地、站点引用闭包内的显式库目标。审计包含 concordance 和 metamorphosis 来源。考虑删除前检查目标、来源及下游用途。报告不是待删除文件清单。
追加 `--lake-review build/lake-review.tsv` 可查看直接使用方、每个模块额外引入的依赖闭包（含自身）和公开定理、引理的候选位置。各闭包可能重叠。没有定理名称的行仍需检查定义、实例和聚合导入。

### 筛选与状态

- 只接受物理、化学、材料科学的具体科学结果。纯数学、通用工具、fork，以及只有程序或未证 `Prop` 的项目排除。名称或 README 不能证明科学内容。
- 优先固定正式 GitHub Release 的提交，并核查许可、第三方声明、源码和依赖。论文直接引用的作者版本标签可作为手工选录依据；记录标签、完整提交、对应论文及 GitHub Release 状态，逐文件核对许可范围并完成同等验证。作者发布的 Zenodo 版本归档也可用于手工选录，但须核实作者与仓库关系、版本 DOI、许可对选定源码的覆盖，并逐文件比较固定 GitHub 提交，记录归档校验和与比较结果。不得把 Zenodo 归档称为 GitHub Release。无可追溯版本、许可不明、缺证明或无法安全验证时，记录暂缓理由，不计入已入库。
- `hold-insufficient-evidence` 表示真实证据缺口，须说明缺什么；`exclude-no-physical-lean-result` 表示没有相关证明；`review-possible-overlap` 表示发现潜在重复或关系、等待裁定。明确区分等待验证与已验证待合并。合格且无冲突的结果继续验证入库。
- `admitted-selected` 表示选定声明已合并。重跑 `merge_screen.py` 时按仓库和学科保留这四种人工筛选结果，根据当前目录及来源表重算入库映射。
- 逐命题核查定义、假设、结论、版本及与已有理论的区别。相同声明复用；特例、推广和前提关系先记录证据，再交 GPT-6.2 Sol medium 统一合并。不得凭名称推断命题依赖，不提前占用永久 ID。
- 以所选 Lean 定理为入口，只导入声明需要的定义、引理及传递依赖。不得因属于同一上游仓库引入无关模块。编译确认未用的导入可以删除，但须记录移植修改、保留许可并重查目标公理。为满足 Lean 模块依赖，必要时保留较粗粒度上游文件，注明其中未选录声明。

### 验证、记录与交接

遵循下方三步。审阅源码后，在适当隔离环境编译目标及依赖，检查目标 `#print axioms`；只接受 `propext`、`Classical.choice`、`Quot.sound`。不直接运行上游脚本。工具链移植逐文件记录修改及实际修改模型。未修改导入保留上游来源，不填本项目证明作者。预审不能代替人工科学审核。

每批结束更新该仓库在 CSV 中的全部行，保留原证据及映射，说明固定版本、科学范围、验证结果和剩余问题。入库后填写 `atlas_import`、`library_ids`、`theory_ids`、`proposition_ids`；不改其他会话的行和字段。将可重放配方、日志和去重建议交给合并者。合并时重读共享文件、核查 ID 和依赖，再更新目录、导入入口、来源及预审记录。运行目录、命题历史和相关构建检查。并行期间不生成共享证明快照，不自行提交。

每批结束运行 `python3.11 scripts/survey/merge_screen.py`，按固定提交核对[导出的 Lean 库](../../census/survey/used-libraries.csv)。原始仓库、许可、版本维护在来源登记中，检索证据维护在分学科表。已用但没有检索记录的库自动补入合并清单。字段见[导出说明](../../census/survey/README.md)，不手改导出文件。

### 选择物理结果

从[公开仓库普查](README-sweep.md)输出的 `screen.csv` 或本地选录表开始。逐行对照原 Lean 声明、假设和定义，检查目录、已导入模块及现有命题。同名理论可能使用不同模型或归一化。候选只列直接涉及物理、化学或材料科学的结果；纯数学、通用工具以及仅靠仓库标题支撑的科学主张不在范围内。

短名单用于发现线索。发行版提交须与默认分支分开检查。选择显式永久理论和命题 ID；现有 `todo` ID 仅在名称和设置完全一致时保留。配方中的新 ID 不构成预留。未修改上游工作不填模型作者。科学预审笔记不是人工批准。

### 三步操作

1. **准备。** 新结果以 [blasius.toml](blasius.toml) 为模板，重放可用 [ising.toml](ising.toml)。Blasius 示例是系数为一缩放下半轴上的存在唯一性；两个示例现均重放已有条目，新工作须使用新 ID 并重查当前目录。FL-23 是另一缩放下的相似约化。运行上方 Prepare 命令，审查打印的 `build/imports/<library>/<digest>/` 下文件、许可和 `proposal.patch`。此步不运行上游程序。补丁包含目录条目、原文件、PORTING.md、库登记、Lake 导入、审核笔记和导入文档。首次导入须给每个命题明确角色、假设、结论、范围限制和标题评估；标题评估不得用于登记人工审核。
2. **验证。** 审查代码后才把路径最后的 64 字符部分作为 DIGEST，使用上方 Verify 命令。Lean elaboration 能执行宏，临时目录不是安全沙箱；不熟悉的来源使用隔离环境。验证使用暂存文件、不重新获取，以本地工具链按给定顺序编译，通过 `#print axioms` 检查指定声明并写 `axioms.txt`。只接受上述三公理，不运行上游 lakefile、脚本或工作流。
3. **应用。** 审查确切差异后，在第二步添加 `--apply`。脚本复查摘要、重新编译、重算补丁并执行 `git apply`，不暂存、不提交。冲突须重新准备方案。脚本运行库及导入根构建、命题历史与 `scripts/check.sh`。集成失败会把已应用修改留在工作树供检查；提交前核对报告结果。不生成证明快照。匹配已引入代码的配方仅作只读重放。

### 未登记的仓库

在配方加入上方 `[upstream]` 表，替换示例值。配方顶层指定完整上游提交号（40 或 64 个十六进制字符）。排除 fork，使用准确公开 GitHub URL；固定版根目录 LICENSE 和 lean-toolchain 须与登记一致。其他根目录署名文件列入顶层 `notices` 数组。

已登记 reference 库的提交须与 `census/survey/` 下固定发行版审计一致。未登记仓库由补丁添加原始来源记录。选定模块检查不验证整个发行版。自动流程仅支持未修改的 MIT 或 Apache-2.0 导入。模块路径默认相对仓库根，除非在 `check_catalog.upstream_path` 登记（如 HubbardMoments 的模块及工具链文件在 `lean/`）。本地依赖列在消费者前。需移植、非标准根、多包许可或修改现有证明时，按[手工导入流程](../../docs/imports.md)，另行登记适配及实际作者。脚本不裁定新颖性、物理有效性或法律兼容性。

离线测试：`python3 -m unittest discover -s tests -p test_admit.py`。

### 已选导入与开放依赖

上方表仅列选定声明：FL-26 为半轴 Blasius 边值问题存在唯一性；BC-13 为 Wyman 联动积分，同源稳态扩散公式已由 CE-06.5 覆盖；CD-26 为有限方形环面投影 Hubbard 模型四阶谱矩；KN-15 为指定七反应网络的四个正稳态及线性稳定性；EA-26 为恒载相场模型沿指定余弦扰动的单侧失稳；EA-27 为谐弹性连续杆裂纹速度和阈值，离散链参数特例尚未导入。各配方链接见上表。

重放检查固定文件和目录映射，不表示人工科学批准或全库覆盖。[EA-25](leansolid.toml)包含抽象弱解结果和带几何表面牵引力的 C¹ 边界版本，LeanSolid 来源未修改。[PDEAtlas](../../vendor/BettiPDE/PORTING.md)和 [SymLean](../../vendor/BettiCAS/PORTING.md) 依赖分别引入；配方只选择 LeanSolid 文件。完整移植的本地验证须备齐依赖源码，运行 `lake build LeanSolid CoelestisImports`。

[DF-23](formalchem-pde.toml)选取连续体系稳定性估计及独立的双态半范数消失判据；第二条假设至少一个态的固定自旋分量几乎处处非零。见[三个依赖移植](../../vendor/FormalChemPDE/PORTING.md)。两条选定声明均未修改，使用 `lake build FormalChemPDE CoelestisImports` 构建。

**手工移植。** [CD-27](fermionic.toml)登记上游声明；依赖需要证明适配，因此该配方不能通过未修改来源流程重放全部移植。[FermionicLean](../../vendor/FermionicLean/PORTING.md)列出确切修改。QI-06 也手工移植，修改见 [LocalityLean](../../vendor/LocalityLean/PORTING.md)，并使用 LinearAQFT、LocalAlgebrasLean、BosonicLean 模块。新增 BosonicLean 模块在两个固定版本的字节一致。
