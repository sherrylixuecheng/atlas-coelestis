# 上游 Lean 入库 · Importing upstream Lean proofs

`admit.py` is a Python 3.11+ command. It needs Git, authenticated GitHub CLI,
and Atlas's pinned Lean/Lake environment. The Python code uses the standard
library. Run from the repository root with `python3`, `lake` and `lean` on PATH.

## 后续批次工作入口 · Batch admission workflow

从 [screen-merged.csv](../../census/survey/screen-merged.csv) 开始。它是持续更新的
筛选台账，不是已入库证明数。一个仓库可能有多行，按规范化的 GitHub 仓库名
一起处理。核对当前目录、来源库、已有认领及正在进行的会话；每个子智能体负责
5 个库，认领前检查 `build/admission-claims/`，用原子创建目录避免本地重复认领。
认领仅对共享此工作区且遵守该约定的会话有效。记录仓库、会话与状态，保留到合并结束。
不要覆盖其他会话的修改。

筛选台账中的 `build/admission-prep/` 路径指向工作区内的临时调查材料，`build/` 不随仓库发布。它们仅标示本机检查位置，不应作为公开读者可访问的证据。公开引用应使用固定提交、上游链接和随库保存的来源与许可记录。

### 按命题选录 · Select by proposition

先选科学命题，再定位声明所在的 Lean 模块。配方的 `modules` 仅列这些模块和它们
直接或间接导入、确需复制的模块，按依赖在前的顺序排列。已有的 Mathlib 等依赖直接复用。
不要整仓复制，也不要为了入库而新增指向整个上游项目的 Lake 依赖。每份源码保留署名和
原始文件头，连同 LICENSE、NOTICE 等声明一起收录。手工移植同样记录每份文件的原始路径、
固定提交及本地改动。若同一来源已有文件，复用原来源编号，先核对版本再人工增补。

优先查找 Atlas、Mathlib 和已收录的依赖。若配方列出的依赖与本地模块路径和文件内容
完全相同，工具会复用现有文件，在 `PORTING.md` 记录两处来源，并在验证前构建该依赖。
若目标模块已存在，回到原来源登记命题。遇到同名异文或多个候选时暂停核对。
不同路径或不同定义之间的替换须单独验证假设、类型与结论，记录适配并重新构建。
不要仅凭名称相同改写第三方证明。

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

### 全库依赖检查 · Workspace audit

Run `python3.13 scripts/check_vendor_imports.py --report build/vendor-imports.tsv`
with the pinned Lean toolchain on PATH. This also runs in `scripts/check.sh --lean`.
The audit parses headers without executing vendored code. It rejects duplicate imports,
unreferenced files, modules reachable only through the import root, and redundant
direct imports that are not catalogue anchors.
A `lake-only` module supports an explicit library target outside the catalogue and
local and site reference closure. The audit includes concordance and metamorphosis sources. Inspect that target, its provenance and downstream uses before
considering removal. The report is not a list of files to delete.

### 筛选与状态

- 仅物理、化学、材料科学的具体科学结果。排除纯数学、通用工具、fork、
  只有程序或未证明的 `Prop` 的项目。名称和 README 不能证明科学内容。
- 优先按正式 GitHub Release 固定 commit，核对许可、第三方通知、源码和依赖。
  论文直接引用的作者版本标签可作为人工选录的版本依据。记录标签、完整 commit、
  对应论文和 GitHub Release 状态，逐个核对所选文件的许可范围并完成相同的验证。
  作者发布的 Zenodo 版本归档也可用于人工选录，但须核实作者与仓库关联、版本 DOI、
  许可覆盖所选源码，并逐文件对照固定 GitHub 提交。记录归档校验值与比对结果，
  不将 Zenodo 归档标成 GitHub Release。
  缺少可追溯版本、许可不明、缺证明或无法安全验证时记录暂缓原因，不将其计为入库。
- `hold-insufficient-evidence` 用于确有证据缺口的暂缓，注明缺什么。
  `exclude-no-physical-lean-result` 用于没有相关证明的项目。
  `review-possible-overlap` 用于已发现潜在重复或关联且需裁定的项目，
  明确区分待验证与已验证待合并。符合条件且无冲突的结果继续验证并入库。
- `admitted-selected` 表示选定声明已合并。重新运行 `merge_screen.py` 时，这四类
  人工筛选结论按仓库和学科保留，入库映射从当前目录和来源表重新计算。
- 对每条命题核对定义、假设、结论、版本及与现有理论的差异。相同声明复用；
  特例、推广和前置关系先记录证据，交给 GPT-6.2 Sol medium 统一合并。
  不凭名称推断命题依赖，不提前占用永久编号。
- 以选中的 Lean 定理为入口，仅导入该声明所需的定义、引理及传递依赖。
  不因同属一个上游仓库而引入无关模块。可移除经编译确认未使用的 import；
  记录移植改动、保留许可，并重新核验目标声明的公理。需要时保留较粗粒度的
  上游文件以满足 Lean 模块依赖，说明其中未选录的声明。

### 验证、写入与交接

按下文三步执行。审阅源码后在适当隔离环境编译目标及依赖，核查目标的
`#print axioms`，仅接受 `propext`、`Classical.choice`、`Quot.sound`。
不要直接执行上游脚本。工具链移植须记录逐文件改动与实际修改模型。
原样导入保留上游来源，不填写本项目证明作者。预审不能代替人工科学审核。

每批结束更新 CSV 中该仓库的所有对应行，保留原证据和既有映射，写明固定版本、
科学范围、验证结果及剩余问题。入库后填写 `atlas_import`、`library_ids`、
`theory_ids`、`proposition_ids`，并保持其他会话的行与字段不变。
将可复验的配方、日志及去重建议交给合并者。合并时重新读取共享文件，
核对编号和依赖，再更新目录、导入入口、来源记录及预审记录。
运行目录、命题历史与相关构建检查。并行期间不生成共享证明快照，不自行提交。

每批结束运行 `python3.13 scripts/survey/merge_screen.py`，核对
[导出的 Lean 库](../../census/survey/used-libraries.csv)与固定提交。原仓库、许可和版本
在来源登记表维护，检索证据在学科表维护。已用库缺少搜索记录时会自动补入合并清单。
字段说明见[导出说明](../../census/survey/README.md)。不要直接修改导出文件。

## 选择物质科学命题 · Select a physical result

从[公开仓库检索](README-sweep.md)生成的 `build/github-sweep/physical.csv` 开始。
逐条对照原始 Lean 声明、假设和定义，再检查目录、已引入模块与既有命题。
同名理论可能使用不同的模型或归一化。只把直接涉及物理、化学、材料科学的
结果列为候选。纯数学、通用工具和只有仓库标题支持的科学主张不在此列。

The shortlist is for discovery. Check the release commit separately from
the default branch. Choose explicit, permanent theory and proposition IDs.
Keep an existing `todo` ID only if its exact name and setting match. A new ID
in a recipe does not reserve it. Leave the model author field empty for
unchanged upstream work. Scientific pre-review notes are not human approval.

## 三步运行 · Three steps

1. **预览 / Prepare**. Copy [blasius.toml](blasius.toml) as a template for a new result or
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

2. **复验 / Verify**. Only after inspecting the code, use the final 64-character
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

3. **写入 / Apply**. After reviewing the exact diff, add `--apply` to step 2.
   The script rechecks the digest, recompiles, recomputes the patch and uses
   `git apply` without staging or committing. Conflicts require a fresh proposal.
   It runs the library and import-root builds, proposition history and
   `scripts/check.sh`. Integration failures leave the applied changes in the
   worktree for inspection. Check the reported result before committing.
   No proof snapshot is generated. A matching vendored recipe is a read-only replay.

## 新来源 · A previously unlisted repository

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


## 已核验的选录与待处理项 · Selected imports and open dependencies

| 目录 | 选录范围 | 可重放的配方 |
|---|---|---|
| FL-26 | Blasius 半轴边值问题的存在性与唯一性 | [BlasiusWeyl](blasius.toml) |
| BC-13 | Wyman 联动积分。相同来源的稳态扩散公式已由 CE-06.5 覆盖 | [Chemlib](chemlib-wyman.toml) |
| CD-27 | 投影 Hubbard 模型在有限方格环面上的四阶谱矩 | [HubbardMoments](hubbard.toml) |
| KN-15 | 指定七反应网络的四个正稳态及线性稳定性 | [ZeroOneCRNT](zeroone-crnt.toml) |
| EA-26 | 恒载相场模型沿特定余弦扰动的单侧失稳 | [LeanPF](leanpf.toml) |
| EA-27 | 谐弹性连续杆的裂纹速度与阈值。离散链的参数特例仍未导入 | [LatticeFracture](fracture.toml) |

The table lists selected declarations only. Replaying a recipe checks the pinned files and
catalogue mapping. It does not indicate human scientific approval or whole-library coverage.
The [selection ledger](../../census/survey/physical-selection.csv) records remaining scope and
dependency questions. [EA-25](leansolid.toml) records both the abstract weak-solution result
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

**手工移植 · Manual ports.** [CD-28](fermionic.toml) and [QI-06](locality.toml) record
upstream declarations. Their dependencies required proof adaptations, so these recipes
cannot replay the entire port through the unchanged-source workflow. See the exact edits
for [FermionicLean](../../vendor/FermionicLean/PORTING.md) and
[LocalityLean](../../vendor/LocalityLean/PORTING.md). QI-06 is partial and covers finite qudit
systems with bounded geometry. It also uses modules from LinearAQFT, LocalAlgebrasLean
and BosonicLean. The added BosonicLean module has identical bytes at both pins.
