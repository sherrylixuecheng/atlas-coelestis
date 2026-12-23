# Registering an entry (catalogue, review notes, proof queue)

[中文](#zh) · [English](#en)

<a id="en"></a>

Register only with owner approval. Before editing, run the checkout's
`"$S/checks.sh" EA-20` (substitute the affected IDs). Keep the output outside the repo for
comparison. A prior example illustrates structure. The live catalogue and numbering policy govern.

Splitting Lean code alone changes no scientific IDs, status or coverage. A numbered proposition
should answer a scientific question a reader could ask independently. Several such answers can
share a file and a theory ID. Keep implementation helpers and re-exports out of the count.
If only a subclaim is proved, document the remaining gap before considering a separate admission.

## Shared-file discipline
- Shared files: `Coelestis.lean`, `CoelestisStatements.lean`, `CoelestisTest.lean`, `catalog/*.toml`,
  `catalog/refs/*.bib`, `docs/proposition-review/*`, `docs/proof-queue.local.md`, `titles.json`.
- Other sessions (Claude and Codex) edit them concurrently. Re-read a file immediately before editing,
  make the smallest targeted edit, never rewrite or re-serialise a whole file (`titles.json`: text
  insertion only). Back up each file first.
- Before creating an entry, check again that no other session has already registered the same module
  or theorem (search `catalog/` for the module name). If one has, stop and report.

## Steps
1. **Wire** the module, and any draft it imports that is not yet wired, insert-only into the three root
   import files, each with its Statements/Test sibling. Check the line is not already present.
2. **Catalogue entry**: `status`, `contribution` (`direct`/`derived`), `depends`, `module`, `lean`
   (every name must be declared in the `module` file itself, or `check_catalog.py` fails), `by`,
   `propositions` (explicit ids `XX-NN.k`, names that state the hypotheses truthfully, `depends` between
   propositions), `ref`, `note`. The note states the setting, assumptions, exclusions and actual pending checks.
   - **Split** only when a narrower result deserves an independent theory. Give the child its
     own unused theory ID and proposition IDs. Keep the original ID for the broader parent.
     A local parent with incomplete scope needs an active local proof in `crosslist` for
     `proved-partial`. Keep existing links. Imported parents follow the extensions policy.
   - **Draft ownership** is about unresolved scientific claims. For each old `draft_modules`
     member, map its pending claims to the child's registered declarations. Remove it from the
     parent only if all its pending work has been accounted for or explicitly transferred to
     another tracked entry. Retain mixed or shared drafts with remaining parent claims. An
     imported helper can still contain open work. An unused import proves nothing. Use import
     closure for build wiring only. Omit an empty list. If ownership is unclear, resolve it
     before changing the list.
   - **Promotion** keeps the theory ID and existing proposition identities. First reconcile
     active IDs, tombstones, historical migrations and crosslists. For a first set of owned
     propositions with no prior allocations use `.1`, `.2`, … in deliberate scientific order.
     For additions append above the highest allocated suffix, skipping reserved IDs. Never
     derive IDs from declaration order, copy a crosslisted ID or number a wrapper again.
     EA-20 owns EA-20.1 through EA-20.7 and separately crosslists EA-37.1. With an existing
     `.1` and retired `.2`, the next ordinary addition is `.3`. Follow `docs/numbering.md`
     for any reassignment. Use `proved` only for full stated scope with the required gates.
     It cannot carry `draft_modules`. If parent claims remain, keep partial coverage and
     register the narrower result separately. Account for other unfinished drafts before promotion.
   - **Parent and child terminal states**: a scope-closed child is not evidence that the broader parent is complete. Keep the parent `proved-partial` while any parent-level claim remains open, and retain the child when it has an independent finite, conditional, imported or downstream-useful scope. When the parent statement itself later passes its statement, proof, test, catalogue and comparator gates, promote the parent while preserving its existing IDs and provenance. Then review each child separately. A child that is wholly contained by the completed parent and has no independent scientific boundary may be retired through a recorded migration, with a permanent `retired=true` tombstone, the old ID, the replacement parent and a reason. Never delete the ID silently. Keep children that retain a distinct scope, assumptions, source attribution or downstream dependency. Do not remove a child merely because a parent was promoted.
3. **Authorship** — distinguish assignment from completed work. For each module match the file
   and declarations to a writer's completion handoff with confirmed runtime model and effort,
   a creation patch paired with its writing-session record, or explicit owner confirmation of
   who wrote that exact revision. A queue row can point to this evidence. A claim, scheduled
   model, Git committer, reviewer, build or comparator alone cannot identify the author.
   Use `by` only for the confirmed local proof author on the owning entry. Credit underlying
   drafts separately in the handoff with evidence, not as new assembly work. Preserve existing
   credit and `from`. If evidence for a required attribution is missing or conflicting, leave
   it unresolved in the handoff and ask the owner before registration. Never guess a label.
4. **References** — look up the actual theorem and any correction. Use checked API records with
   doi/eprint/isbn in `catalog/refs/<same stem>.bib`. Metadata alone cannot verify a scientific claim.
   Keep unverified references out of `ref`. Never invent proposition dependencies from theory edges.
5. Check the target trio, then run `python3.11 scripts/check_catalog.py`. Reconcile existing IDs and
   crosslinks before any migration. Preserve imported parents and use the extensions policy for local
   improvements. Retain remaining partial drafts when promoting a subset.
6. **Comparator** — with builds authorized, run `"$S/lean_slot.sh" compare XX-01` for the actual ID
   on sandbox-capable Linux. Only for trusted local code with permission to run unsandboxed use
   `compare-local`. Require exit zero and acceptance for this ID. Both modes write comparator configs.
   Calling `scripts/comparator.py` without `--run` only generates configs.
7. **Three separate decisions.**
   - Proof verification alone never edits review records. Human `reviewed` is never set by
     the agent. Flag changed statements for renewed human review.
   - Complete registration includes AI pre-review metadata for each new active proposition.
     Unless explicitly deferred, read the declaration and definitions following
     [scientific scope](scientific-scope.md). Add one record to the direction's
     `docs/proposition-review/directions-01-20.json`, `directions-21-40.json` or
     `directions-41-55.json` with `id, lean, assumptions, conclusion, gap, role, evidence`.
     Use the exact declaration path and line (`path.lean#L123`). In `titles.json` add
     `id, title` for a genuinely accurate title. For `broad`, `narrow` or `wrong`, also give
     `name, suggested_name, reason`. Follow `docs/proposition-review/README.md`.
     Recheck changed declarations and titles individually. Never bulk-assign ratings.
   - If pre-review is deferred, no placeholder satisfies the gate. Hand off the IDs, paths,
     lines, missing records and next reviewer task. Keep registration pending until completed.
8. Run `"$S/checks.sh" EA-20 EA-37.1` with the actual parent and affected IDs. A theory ID
   selects its children, a proposition ID only itself. Compare both runs by ID and issue.
   `[target]` and `[other]` describe scope, not authorship or age. Without a baseline, origin
   is unknown. Report missing notes, missing ratings, stale evidence and unrelated failures
   separately. Do not edit other sessions' records. Any failing check still blocks a clean run.
9. Re-read the live queue. Update only the authorized rows. Preserve pending verification and claims
   until the applicable checks pass. Report outstanding human and sandbox checks explicitly.

---

<a id="zh"></a>

## 登记理论、预审记录与证明队列

登记须获项目负责人批准。编辑前以受影响编号运行 `"$S/checks.sh" EA-20`，把输出保存在仓库外以便比较。先例只说明结构，实际登记以最新目录和编号规则为准。

单纯拆分 Lean 文件不改变科学编号、状态或覆盖范围。独立编号的命题应回答一个读者可以单独提出的科学问题。多条命题可共用一个文件和理论编号。实现细节与重新导出不计数。若仅证明子命题，先写明余下缺口，再考虑单独入库。

### 并行编辑

三个根导入文件、`catalog/*.toml`、`catalog/refs/*.bib`、`docs/proposition-review/*`、`docs/proof-queue.local.md` 和 `titles.json` 都可能有其他 Claude 或 Codex 会话在写。先备份，写入前重读，只作必要的局部修改。不要重写或重新序列化整份文件，`titles.json` 只作文本插入。新建条目前再用模块名检索目录。若相同模块或定理已被登记，停止重复登记并报告。

### 操作顺序

1. 在 `Coelestis.lean`、`CoelestisStatements.lean` 和 `CoelestisTest.lean` 中补入模块及尚未接入的依赖草稿和它们各自的对应文件，只插入缺失的行。
2. 填写 `status`、`contribution`（`direct` 或 `derived`）、`depends`、`module`、`lean`、`by`、`propositions`、`ref` 和 `note`。每个声明须在所列模块中定义。命题用显式编号 `XX-NN.k`，标题如实写出前提，另列命题依赖。备注说明背景、假设、排除项及真实待核查项。
   - **拆分**　较窄的结论值得独立成理论时才拆。子项使用未占用的理论和命题编号，较宽的母项保留原编号。本库母项用 `proved-partial` 时，`crosslist` 必须指向有效的本库证明。保留已有链接。上游母项遵守扩展规则。
   - **草稿归属**　逐个把原 `draft_modules` 的待证主张对应到子项声明。只有全部待办已解决或明确移交给其他受跟踪条目，才从母项移除该模块。母项仍有待办的混合或共享草稿要保留。被导入的辅助模块可能仍有未完成工作，未用到的导入也不能说明归属。传递导入只用于安排构建。空列表省略。归属不清先查清再改。
   - **升级**　保留理论编号和已有命题身份。先核对有效编号、退役占位、历史迁移和交叉引用。首次分配且无保留编号时按科学顺序用 `.1`、`.2` 等。追加时从已分配的最大后缀之后开始，跳过保留编号。不按文件顺序推断，不复制交叉引用的编号，不给封装重复编号。EA-20 拥有 EA-20.1 至 EA-20.7，另交叉引用 EA-37.1。若已有 `.1` 且 `.2` 退役，下一个通常是 `.3`。重分配遵守 `docs/numbering.md`。只有覆盖全部陈述并通过规定检查时才使用 `proved`，此时不能保留 `draft_modules`。母项仍有缺口时保留部分覆盖，窄结论单独登记。升级前交代其余草稿。
   - **母项与子项的终态**　范围闭合的子项不能证明更宽的母项已经完成。母项仍有任何层面的主张未解决时保持 `proved-partial`；只要子项拥有独立的有限、条件、导入范围或下游依赖，就继续保留。母项本身通过声明、证明、测试、目录和比较器门槛后，升级母项并保留原编号和 provenance。随后逐个审查子项；只有当子项完全被已完成的母项包含，且不再有独立科学边界时，才可通过有记录的 migration 退役。退役必须永久保留 `retired=true` tombstone、旧编号、替代母项和原因，不能静默删除编号。仍有独立范围、假设、来源署名或下游依赖的子项继续保留。母项升级本身不构成删除子项的理由。
3. **署名**　将具体模块和声明与写作者的完成交接（含实际运行模型与推理档位）、创建补丁及对应会话记录，或负责人对该版本的明确确认相匹配。队列可指向证据。仅凭认领、调度模型、Git 提交者、评审者、构建或比较器无法判断作者。`by` 只填写归属条目的已确认本库证明作者。底层草稿另附证据署名，保留原署名和 `from`。证据缺失或矛盾时标记未决，先询问负责人，不能猜测。
4. **文献**　查阅真实定理与勘误。将核对过且含 doi、eprint 或 isbn 的 API 记录放进 `catalog/refs/<同名文件>.bib`。元数据不能证明科学结论。未核实文献不填入 `ref`，不可从理论连线推测命题依赖。
5. 核查目标三份文件，再运行 `python3.11 scripts/check_catalog.py`。迁移前核对编号与交叉引用。保留上游母项，按扩展规则登记本地改进。只升级部分结果时保留剩余草稿。
6. **比较器**　获准构建后在支持沙箱的 Linux 上用实际编号运行 `"$S/lean_slot.sh" compare XX-01`。仅在获准对可信本地代码无沙箱执行时使用 `compare-local`。退出码须为零且该编号明确获接受。两种方式都会生成配置。单独调用 `scripts/comparator.py` 而不加 `--run` 只生成配置。
7. **分别记录三种判断**　验证证明本身不改变审核记录，智能体不得填写人工 `reviewed`。陈述变更需提示重新人工审核。
   - 完整登记还需要逐条 AI 预审。除非明确暂缓，按[科学范围](scientific-scope.md#zh)读声明和定义。在本地 `docs/proposition-review/` 下对应的 `directions-01-20.json`、`directions-21-40.json` 或 `directions-41-55.json` 中写入 `id, lean, assumptions, conclusion, gap, role, evidence`。证据用准确的 `path.lean#L123`。在 `titles.json` 中准确标题填写 `id, title`，若为 `broad`、`narrow` 或 `wrong`，补充 `name, suggested_name, reason`。遵循本地说明，逐项核查变动的声明和标题，不批量赋评级。
   - 暂缓预审时不能用占位符通过检查。交接编号、路径、行号、缺失记录和下位审阅者的任务，完成前保持待登记。
8. 用实际编号运行 `"$S/checks.sh" EA-20 EA-37.1`。理论编号选中全部子项，命题编号只选自身。按编号和问题比较两次输出。`[target]` 和 `[other]` 只指范围。没有基线时无法判断问题来源。分开报告缺失的预审、标题评级、过期证据和无关失败。不改其他会话的记录。仍有失败时不能报告全部通过。
9. 重读最新队列，只修改获授权的行。适用检查通过前保留待验证状态和认领。明确列出未完成的人工审核及沙箱检查。
