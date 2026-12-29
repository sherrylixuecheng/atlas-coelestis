# Proof provenance, fidelity and releases · 证明来源、忠实度与发布

[中文](#zh) · [English](#en)

<a id="en"></a>

Every star in Atlas Coelestis records a physical-science theory in an explicit mathematical setting and may index several [individually numbered propositions](proposition-candidates/). Because a local wrapper, an upstream formalization, a porting fix and the original scientific paper can all meet on the same folio, Atlas separates **four verification axes** and **four attribution roles** rather than collapsing trust into a single badge.

<a id="four-verification-axes"></a>
## Four orthogonal verification axes

None of the four signals below implies any of the others:

| Axis | Catalogue / export fields | Question answered |
|---|---|---|
| **1. Scope coverage** | `status`, `coverage` | How much of the entry's stated model scope currently has a Lean proof (`proved`, `imported`, `imported-improved`, `proved-partial`, `todo`, etc.)? |
| **2. Statement fidelity** | `fidelity`, `note` | How closely does the written Lean theorem match the named physical theory, rather than a narrowed special case or an assumed intermediate step? |
| **3. Machine verification** | `module`, `lean`, `sandbox` (`catalog/verification/linux.json`) | Does the proof elaborate under the pinned Lean kernel without `sorry` or custom axioms, and match its `CoelestisStatements/` contract under sandboxed `lake comparator`? |
| **4. Human scientific review** | `reviewed` (`"<name> YYYY-MM-DD"`) | Has a domain specialist independently checked the Lean definitions, hypotheses and conclusion against the cited scientific literature? |

### Statement fidelity (`fidelity`)

Setting `fidelity` never changes `status`: a proof can be machine-verified (`status = "proved"`) while formalizing a narrower regime or taking a physical step as an explicit hypothesis. Conversely, `fidelity = "faithful"` may stand alongside `coverage = "partial"` when an entry faithfully formalizes the exact sub-claim stated in its title while the broader parent scope remains open.

| `fidelity` value | Meaning |
|---|---|
| `faithful` | The formal hypotheses and conclusion match the named theory in its stated setting without unlabelled narrowing or assumed key steps. |
| `labelled-version` | Formalizes a narrower model or regime explicitly named in the entry title; unless a counterexample justifies the restriction, the owed general theorem is stated in `note`. |
| `narrowed-unlabelled` | The formal statement restricts dimension, regularity or regime more narrowly than the entry title announces. |
| `key-step-assumed` | An essential analytical or physical derivation step is supplied as an explicit theorem hypothesis rather than derived. |
| `conclusion-in-definition` | The target physical relation is baked into a local definition so the theorem reduces to unfolding or routine algebra. |
| `vacuous` | Hypotheses are mutually contradictory or satisfied only by degenerate trivial objects. |
| `mismatch` | The Lean declaration proves a mathematically valid claim different from the named physical theory. |
| `uncertain` | Correspondence with the primary literature awaits closer audit. |

If a statement is suspected of misrepresenting the physical theory in an unresolved way, set `status = "disputed"` and explain the discrepancy in `note`.

<a id="drafts"></a>
## Proof progress and pending states

- `todo` — Targets awaiting a local draft or upstream import. It makes no claim about whether the scientific problem itself is open.
- `port-pending` — Copied upstream files awaiting Atlas verification. Each `port_sources` anchor names a vendored `library:Module#theorem`; once verified, audit scope before moving anchors into `from` and assigning an admitted status.
- `proof-written` — Unverified local drafts listed in `draft_modules` (each with matching statement, proof and test files). Presence of all three files does not certify compilation, comparator acceptance or scientific scope.
- `proved-partial` — Points via `crosslist` to at least one numbered result owned by another `proved` entry, or owns its own assembly `module` and `lean` (owner decision 2026-12-24), covering only the listed special cases or intermediate steps. Both local and imported partial entries may also list unverified `draft_modules`. When a module mixes admitted propositions with pending work, inspect verification per declaration rather than per file.

All four statuses count as **pending** in the README summary, satisfy no full prerequisite edge, keep authorship credit on the owning proof entry, and remain distinct from `reviewed`.

## Attribution roles and citation roles

Atlas separates four distinct contributors on every folio:

1. **Scientific literature (`ref`, `ref_roles`)** — Verified bibliographic keys in `catalog/refs/`. [Seven citation roles](../literature/README.md) (`original`, `proof`, `model`, `derivation`, `conjecture`, `background`, `formalization`) explain why an entry or specific proposition cites a work. A citation role never substitutes for `from`, `by` or `reviewed`.
2. **Upstream Lean libraries (`from`)** — Original open-source formalizations imported or required under their own licences and pinned commits.
3. **Porting compatibility fixes (`fixed_by`)** — Exact `vendor/`-relative file paths mapped in [`catalog/ports/fixes.toml`](../catalog/ports/fixes.toml) and documented in `vendor/<lib>/PORTING.md`. Where a file is known to have been modified during porting without a confirmed fixer record, it is credited to `Claude Opus 5.5 medium` (owner direction 2026-12-23). A compatibility edit elsewhere in a file does not imply that every theorem in that file changed.
4. **Local proof authorship (`by`, `contribution`)** — `by` records the local proof writer on entries that own a local proof (`Claude Opus 5.5 medium` or `GPT-6.2 Sol medium` for new proofs; historical records retain accurate legacy labels until a verified replacement lands; historical `Claude Opus 5.5` credits use `medium` by project convention). Queue claims, re-verification runs and human reviews never alter `by`.

| Local proof field | Meaning |
|---|---|
| `status = "proved"` | Owns a local proof declaration in `Coelestis/` (including wrappers around upstream theorems). |
| `contribution = "direct"` | Proved directly in Atlas, with no claim of historical mathematical priority. |
| `contribution = "derived"` | Derives a further scientific corollary or extension from earlier formalizations. |
| `contribution = "wrapper"` | Adapts definitions, interfaces or notation around an existing upstream proof (retain `from`). |
| `contribution = "prior-project"` | Carries over a proof from earlier project work. |

Examples of combined provenance:
- **[QM-02](../Coelestis/QuantumFoundations/Variational.lean)** (`contribution = "wrapper"`) proves agreement between two ground-state energy definitions while importing the variational bound and attainment (`rayleigh_ge_groundEnergy`, `groundEnergy_attained`) from [FormalChem](../vendor/FormalChem/ChemPaperLib/QuantumChemistry/VariationalPrinciple.lean).
- **EM-02** (from `MAS_QAS` project E task T4, previously held at `fa55326`) is provisionally indexed pending human statement review and sandboxed comparator verification.
- **FermionicLean / LocalityLean** dependency adaptations (`GPT-6.1 Sol medium` and `GPT-6 Luna high`) are recorded as porting fixes while all selected theorems keep their upstream authorship.

<a id="extensions"></a>
## ✦ Imported & extended (`imported-improved` and `imported-statement-extended`)

Whereas a porting fix (`fixed_by`) merely adapts existing code to compile on the pinned toolchain, a **scientific extension** adds an independently checkable mathematical or physical conclusion. For instance, in [PL-02](../catalog/45_Plasma.toml), `stoodfast-lean` supplies the linearized electrolyte response and planar screening length, while local entry [PL-24](../Coelestis/Plasma/DebyeYukawa.lean) connects that response to the 3D Yukawa potential and proves radial uniqueness under prescribed flux and decay (leaving the nonlinear Poisson–Boltzmann regime open).

| Field | Rule |
|---|---|
| `status = "imported-improved"` | Retains `from` and active upstream proofs with original library, commit pin and proposition IDs intact. |
| `status = "imported-statement-extended"` | Retains upstream `Prop` statements (`from`) alongside separately owned local proofs in `extensions`; does not claim the upstream conjecture itself is proved (`coverage = "partial"` unless full stated scope is proved). |
| `coverage` | `"partial"` or `"full"` judged against the combined scope stated by the parent entry; independent of `reviewed`. |
| `extensions` | Nonempty deduplicated subset of `crosslist` naming active `direct` or `derived` local proposition IDs (compatibility fixes, ordinary graph links and `wrapper` entries do not qualify). |
| `by` | Recorded on the owning `proved` entry of each extension, never overwriting upstream authors on the imported parent. |

Each extension proposition ID is counted once globally even when cross-listed by multiple parents, and creates no implicit prerequisite edge.

## File comparison against upstream pins

When both a vendored copy and an upstream pin exist, the reader displays both and compares exact bytes:
- **FormalChem** file hashes are checked against Git blob IDs in [`formalchem-blobs.json`](generated/formalchem-blobs.json) from the pinned [FormalChem Git tree](https://api.github.com/repos/FormalChem/FormalChem/git/trees/6a2891c97fc0e9b5d9a153b64e7c3cad4e5c516d?recursive=1). Refresh from the complete untruncated tree and audit [`vendor/FormalChem/PORTING.md`](../vendor/FormalChem/PORTING.md) whenever bumping the pin.
- **“Unchanged copy”** means solely that the local `.lean` file is byte-identical to the pinned upstream blob. A directory source in which any file changed is labelled **“Locally modified”**, with per-file status shown in the listing. Libraries fetched via Lake rather than copied into `vendor/` (such as `Mathlib`), or external-only links, are not counted as locally archived `vendor/` copies; see [import notes](imports.md).

## Linux sandbox receipts

The versioned ledger [`catalog/verification/linux.json`](../catalog/verification/linux.json) binds each verified theory ID to the exact declarations, transitive source hashes and Lake configuration checked by `lake comparator` inside a Linux `bubblewrap` sandbox. Keep raw runner receipts privately under `build/verification/` and import only from trusted Linux runners:

```sh
python3 scripts/sandbox_receipts.py --bundle project.tar.gz accepted-receipt.json
python3 scripts/export_sky.py
```

Running `python3 scripts/sandbox_receipts.py` without arguments validates the committed ledger offline without invoking Lean (also run by lightweight checks). The public ledger stores bundle/receipt SHA-256 digests, transitive source and Lake config hashes (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`), permitted axioms (`propext`, `Quot.sound`, `Classical.choice`), declaration names, UTC timestamp and kernel verdict, omitting private runner paths and logs. Any edit to a proof, statement, target list, transitive dependency or Lake configuration invalidates the match until re-verified. Sandbox receipts certify kernel and statement-contract equivalence, never human scientific review.

## Suggested Zenodo release workflow

1. **Freeze a reviewed commit** containing Lean trees, statements, tests, catalogue, bibliography, scripts, `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`, recording exact checks passed.
2. **Preserve third-party rights**: keep `vendor/` paths, licences, notices, `PORTING.md` histories and file-comparison manifests intact, and list Lake-required dependencies by repository and commit without counting upstream proofs as Atlas-authored results.
3. **Verify the release** with a clean build, tests and sandboxed comparator. For a clean site snapshot set `ATLAS_RELEASE_SNAPSHOT=1` when running `scripts/build_pages.sh`. Follow the [archive checklist](archive.md) to verify the attachment against the commit.
4. **Version via Zenodo**: publish successive snapshots under [Zenodo version DOIs](https://help.zenodo.org/docs/deposit/manage-versions/) and cite the specific version DOI together with the catalogue ID, Lean declaration and source path.

---

<a id="zh"></a>

## 中文说明：证明来源、忠实度与发布

天穹图谱中的每颗星对应特定数学设定下的一条物质科学理论，其下可包含多个[独立编号的子命题](proposition-candidates/)。由于同一页手稿可能同时汇聚原始科学论文、上游开源 Lean 库、移植兼容性修复与本库证明，我们将**四条核验维度**与**四类署名角色**严格正交分离，避免用单一标签掩盖证据边界。

### 四条正交核验维度

以下四项信号彼此独立，任一项均不能自动推出其余三项：

| 维度 | 目录 / 导出字段 | 回答的核心问题 |
|---|---|---|
| **1. 范围覆盖度** | `status`、`coverage` | 条目所声明的模型范围内，目前有多少已有 Lean 证明（`proved`、`imported`、`imported-improved`、`proved-partial`、`todo` 等）？ |
| **2. 陈述忠实度** | `fidelity`、`note` | 写下的 Lean 定理究竟完整刻画了所命名的物理理论，还是收窄到了特定子模型、或把关键物理步骤留作了前提？ |
| **3. 机器内核核验** | `module`、`lean`、`sandbox`（`catalog/verification/linux.json`） | 证明是否在固定版本 Lean 内核下无 `sorry`、无自定义公理通过编译，并在 Linux 沙箱中通过 `lake comparator` 双树契约比对？ |
| **4. 专家科学审阅** | `reviewed`（`"<姓名> YYYY-MM-DD"`） | 领域学者是否已对照原始科学文献，独立核实了定义、物理假设、适用域与结论？ |

#### 陈述忠实度（`fidelity`）分级

设置 `fidelity` 不会改变 `status`：一条 `status = "proved"` 的定理完全可能只证明了命名特例或假设了中间步骤；反之，当子条目忠实证明了标题写明的局部命题、而父理论整体范围尚未闭合时，`fidelity = "faithful"` 也可与 `coverage = "partial"` 并存。

| `fidelity` 取值 | 含义 |
|---|---|
| `faithful` | 形式化假设与结论在所声明设定下完整对应目标理论，无未标明的范围收窄或跳步假设。 |
| `labelled-version` | 证明了标题已明确标出的受限模型或特例；除非已有反例证明一般情形不成立，否则仍在 `note` 中写明尚待补齐的一般定理。 |
| `narrowed-unlabelled` | 形式化陈述在维数、正则性或物理区间上窄于条目标题所宣称的范围。 |
| `key-step-assumed` | 关键物理或分析推导步骤被直接作为定理显式前提输入，尚未从更基础条件推出。 |
| `conclusion-in-definition` | 待证核心物理关系被预先写进了局部定义，使定理退化为展开定义或简单代数化简。 |
| `vacuous` | 假设之间相互矛盾，或仅被平凡退化对象满足。 |
| `mismatch` | Lean 声明本身数学正确，但所证内容与命名的物理理论并非一事。 |
| `uncertain` | 与原始文献的精确对应关系仍待深入核查。 |

若怀疑某条形式化陈述偏离了物理理论原意且尚未厘清，应设为 `status = "disputed"` 并在 `note` 中写明原因。

### 证明进度与待完成状态

- `todo`：尚待本地草稿或上游导入，不代表该问题在科学界是否仍属未解问题。
- `port-pending`：上游源码已拷入仓库但尚待本库核验；`port_sources` 逐一锚定 `library:Module#theorem`，核验范围后再迁入 `from` 并赋予正式准入状态。
- `proof-written`：`draft_modules` 中列出的本地待验草稿（含陈述、证明与测试三套文件）；三套源码齐全并不代表已通过编译、比较器或范围审核。
- `proved-partial`：通过 `crosslist` 指向其他 `proved` 条目名下的至少一条已编号结果，或自身拥有组装模块 `module` 与 `lean`（负责人 2026-12-24 决定），仅覆盖所列特例或中间步骤。本地与导入的部分覆盖条目均可在 `draft_modules` 附列未验证草稿；同一文件混有已准入命题与待验声明时，须按声明逐条核对。

以上四种状态在首页统计中均归入**待完成（Pending）**，不构成完整前置满足，署名留在实际拥有证明的条目上，并与 `reviewed` 独立维护。

### 四类署名角色与引文角色

每页手稿严格区分四类贡献来源：

1. **科学文献（`ref`、`ref_roles`）**：指向 `catalog/refs/` 中经核验的文献键。[七种引用角色](../literature/README.md#引用角色)（`original`、`proof`、`model`、`derivation`、`conjecture`、`background`、`formalization`）说明该条目或子命题为何引用该文献；引用角色不能替代 `from`、`by` 或 `reviewed`。
2. **上游开源 Lean 库（`from`）**：保留原项目许可证、作者署名与固定提交号。
3. **移植兼容性修复（`fixed_by`）**：在 [`catalog/ports/fixes.toml`](../catalog/ports/fixes.toml) 中按相对 `vendor/` 的精确路径登记修复模型，并在对应 `vendor/<lib>/PORTING.md` 说明改动内容。已知有移植修改但无法确认修复模型的文件统一记为 `Claude Opus 5.5 medium`（负责人 2026-12-23 决定）。文件内他处的兼容性调整不代表其中每条定理均被改动。
4. **本地证明作者与贡献类别（`by`、`contribution`）**：`by` 仅用于拥有本库证明的条目（新证明限 `Claude Opus 5.5 medium` 或 `GPT-6.2 Sol medium`；既有历史记录保留原署名直至独立重写通过核验；早期 `Claude Opus 5.5` 记录按惯例统一标为 `medium`）。任务认领、复验运行与人工审阅均不改变 `by`。

| 本地证明字段 | 含义 |
|---|---|
| `status = "proved"` | 在 `Coelestis/` 中拥有本库证明声明（含对上游结果的接口封装）。 |
| `contribution = "direct"` | 在本库直接写出的证明，不主张数学史上的优先权。 |
| `contribution = "derived"` | 基于已有形式化结果进一步推出的科学推论或扩展。 |
| `contribution = "wrapper"` | 对已有上游证明做定义、接口或记号转换（同时保留 `from`）。 |
| `contribution = "prior-project"` | 沿用早期关联项目已完成的证明。 |

### ✦ 引入并拓展（`imported-improved` 与 `imported-statement-extended`）

移植修复（`fixed_by`）仅解决工具链兼容编译；**科学拓展**则在此基础上新增可独立核验的物理或数学结论。例如 [PL-02](../catalog/45_Plasma.toml) 由 `stoodfast-lean` 提供线性电解质响应与平面屏蔽长度，本库条目 [PL-24](../Coelestis/Plasma/DebyeYukawa.lean) 进一步将该响应连接至三维 Yukawa 势并证明给定通量与衰减条件下的径向唯一性（非线性 Poisson–Boltzmann 情形仍留待后续）。

- `status = "imported-improved"`：保留上游 `from`、库名、固定版本与原命题编号不变；`coverage` 按合并后对父条目目标范围的覆盖度标为 `"partial"` 或 `"full"`；`extensions` 必须是 `crosslist` 的非空无重子集，仅收录 `direct` 或 `derived` 实质新增证明（兼容性修复、普通连线与 `wrapper` 不计）；`by` 留在各扩展所属的 `proved` 条目上，绝不覆盖上游作者署名。
- `status = "imported-statement-extended"`：保留上游仅陈述的 `Prop` 定义及来源，`extensions` 指向独立拥有的本地补充证明；不代表上游原猜想本身已被证明（未覆盖全部目标范围时 `coverage` 记为 `"partial"`）。

### 上游文件字节比对

同时存在本地 `vendor/` 副本与上游固定链接时，阅读器逐文件做精确字节比对（FormalChem 对照 [`formalchem-blobs.json`](generated/formalchem-blobs.json) 中的 Git blob ID；升级版本时须从完整未截断 Git 树刷新清单并复核 [`vendor/FormalChem/PORTING.md`](../vendor/FormalChem/PORTING.md)）。`Unchanged copy`（原样收录）仅表示本地文件与固定上游字节完全一致；目录来源中只要任一文件有改动即标为 `Locally modified`，可在文件列表逐一查看。通过 Lake 依赖拉取而未拷入 `vendor/` 的库（如 `Mathlib`）或纯外部链接不计入本地 `vendor/` 归档；详见[引入说明](imports.md)。

### Linux 沙箱回执与 Zenodo 发布建议

- **Linux 沙箱回执**。按[导入步骤](#linux-sandbox-receipts)提供可信回执及匹配的冻结包，再导出星图。无参数运行 `python3 scripts/sandbox_receipts.py` 可离线核对[台账](../catalog/verification/linux.json)。声明、证明、传递依赖或 Lake 配置变化后须重新核验。人工科学审阅单独记录。
- **Zenodo 发布**。冻结已审核提交，保留第三方署名、许可、移植记录和比对清单。在干净环境复核构建、测试与沙箱结果。正式构建站点时设置 `ATLAS_RELEASE_SNAPSHOT=1`，按[归档清单](archive.md)核对附件。按 [Zenodo 版本机制](https://help.zenodo.org/docs/deposit/manage-versions/) 逐版发布，引用具体版本 DOI。
