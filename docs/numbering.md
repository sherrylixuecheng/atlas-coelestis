# Catalogue numbering · 目录编号规则

[中文](#zh) · [English](#en)

<a id="en"></a>

The `stage` field in [`catalog/retired/numbering.toml`](../catalog/retired/numbering.toml) governs identifier stability. Always cite the catalogue Git revision alongside theory or proposition IDs. When a single Lean declaration serves multiple scientific contexts, share it via [`crosslist`](knowledge-graph.md#one-declaration-several-scientific-contexts) rather than minting duplicate proposition IDs.

- **During `stage = "curation"`**: Simultaneous renumbering or slot-reuse edits must record an append-only `[[migration]]` batch in `numbering.toml` and update all inbound references in the same commit. Ordinary additions using previously unused numbers need no migration entry.
- **At the explicit freeze (`stage = "frozen"`)**: Set `stage = "frozen"` in a dedicated commit after the final migration passes CI. Thereafter new IDs may still be added, but existing IDs are permanent, tombstones are retained forever, and curation is never reopened.

<a id="numbering-and-scientific-coverage"></a>

## Numbering and scientific coverage

A proposition ID makes a public declaration traceable. Register public support results
with their role in the existing title or note. For coverage, count distinct scientific
claims within the parent's stated scope and report the number of active IDs separately.
Standard derivation steps and formalization infrastructure can be counted as support.

Use `role="step"` for an intermediate derivation and `role="support"` for a result
that implements the formal model. The manuscript folds these groups separately.
Search by ID or declaration opens the corresponding group. Omitting `role` leaves
the entry visible without assigning scientific significance. Neither role changes
the ID, proof status, verification targets or dependencies. An optional `name_zh`
gives the Chinese title and must match the same statement as `name`.

Choose the lead result by how closely it matches the named theory and record source
claims still missing. For instance, a parameterized consequence of several equations
should cite those equations and its added hypotheses. Reserve a quoted equation number
for the parameter range and setting stated in the source.

Use the existing ID and `crosslist` when the same declaration serves another parent.
For different declarations, verify that a proposed survivor actually implies the other
claim under its assumptions, including model, units and parameter range. Keep special
cases with independent scientific or downstream value. Record local extensions and
corrections explicitly. A result missing from one cited paper still needs a literature
check before any claim of research novelty. Retire a substantive redundant ID only with
owner approval after checking inbound references. Keep a tombstone with the reason and
the surviving ID, when one exists. Use `repoint` only under the type-equality rule below.

## Migration operations during curation

Append one `[[migration]]` block in the same revision as the catalogue edit:

```toml
[[migration]]
reason = "Move the second proposition into the retired first slot"
reuse = ["XX-01.1"]
moves = { "XX-01.2" = "XX-01.1" }
```

| Key | Purpose and invariants |
|---|---|
| `moves` | Renames active theory or proposition IDs simultaneously (swaps are allowed). Moving a theory preserves child `.N` suffixes unless full destination IDs are specified; declarations, sources, files and kinds stay unchanged (rename titles separately). Omit `moves` when filling a retired slot with brand-new material. |
| `reuse` | Lists retired tombstone IDs being refilled in this batch and removes their old tombstones (child tombstones not listed in `reuse` must be kept). |
| `drop` | Deletes an ID outright with no tombstone (`drop = ["XX-07"]` removes the theory and all its propositions/tombstones; `drop` on a retired tombstone frees that ID for immediate reuse). Reserved strictly for entries with zero scientific content (e.g., a placeholder concluding `True`). |
| `repoint` | Points an active local proposition ID at a different Lean declaration with an **identical type** (e.g., deleting an assembly wrapper via `repoint = {"XX-07.3" = "Coelestis.Dir.original_name"}`). ID, parent, kind, source and file stay fixed, and the target declaration must not belong to another ID. Verify type equality in Lean first; any statement change requires a new ID. |

In every migration commit, update all inbound links (`depends`, `crosslist`, `extensions`, `ref_roles`, `catalog/explain/`, `concepts/*.toml`, Lean docstrings, and hand-written site mappings in `site/js/`) and never carry a `reviewed` signature across changed content.

## Verification commands

```sh
python3 scripts/check_proposition_history.py --base HEAD
python3 scripts/check_catalog.py
python3 -m unittest discover -s tests -p 'test_proposition_history.py'
```

---

<a id="zh"></a>

## 中文说明：目录编号规则

[`catalog/retired/numbering.toml`](../catalog/retired/numbering.toml) 中的 `stage` 字段控制编号迁移策略。在论文或外部文档中引用编号时，请同时注明仓库提交版本。同一条 Lean 声明出现在多个科学语境时，请使用 [`crosslist`](knowledge-graph.zh-CN.md#one-declaration-several-scientific-contexts)，不要为同一声明重复分配多个有效子命题编号。

- **整理阶段（`stage = "curation"`）**：每组同时生效的改号、填补退役空槽或声明重指向，必须在同一次提交中向 `numbering.toml` 追加一个 `[[migration]]` 批次并同步更新全仓引用。使用全新编号的常规新增无需登记迁移。
- **冻结阶段（`stage = "frozen"`）**：最后一次迁移通过 CI 后，由项目负责人用单独一次提交将 `stage` 设为 `"frozen"`。冻结后仍可新增编号，但既有编号永久固定、墓碑记录永久保留，且不再重开整理阶段。

### 编号与科学覆盖

子命题 ID 用于追溯公开声明。公开辅助结果也可登记，在现有标题或备注中写明用途。
统计母条目的覆盖时，按其科学范围内不同的结论计数，并另报有效编号数。标准推导步骤与形式化基础设施计入辅助结果。

中间推导标为 `role="step"`，实现形式化模型所需的辅助结果标为 `role="support"`。
手稿分别折叠这两组，按编号或声明名检索可以直接展开目标所在组。未标注的条目默认展开，
不据此判断科学价值。分组不改变编号、证明状态、验证目标或依赖关系。
可选的中文标题 `name_zh` 应与英文标题 `name` 对应同一条声明。

按对原科学命题的忠实程度选主定理，列出原文中仍缺的结论。由多个公式和附加假设推导出的变体，注明实际使用的公式和假设。
直接引用某个式号时，核对原文的参数范围和设定。

同一声明服务于多个母条目时沿用原 ID，通过 `crosslist` 关联。不同声明拟去重时，先确认保留项在被替换项的假设下能推出后者，核对模型、量纲和参数。
保留有独立科学价值或下游用途的特例，明确标注本库的扩展和勘误。单篇论文未写过的结论仍需查阅其他文献才能主张科研新颖性。
实质重复项经负责人批准并核对入站引用后方可退役，留下墓碑、原因和可用的保留编号。`repoint` 须满足下文的类型一致条件。

### 整理阶段的四类迁移操作

在修改目录的同一修订中向 `numbering.toml` 末尾追加批次（只增不改）：

```toml
[[migration]]
reason = "将第二个子命题移入已退役的第一个编号槽"
reuse = ["XX-01.1"]
moves = { "XX-01.2" = "XX-01.1" }
```

| 字段 | 用途与约束 |
|---|---|
| `moves` | 同时迁移理论或子命题编号（支持直接互换）。迁移理论编号时默认保留子命题 `.N` 后缀（除非显式写出完整目标编号），其声明、来源、文件与类型须保持不变，标题改名另行处理。若用全新内容填补退役空槽，可省略 `moves`。 |
| `reuse` | 列出本批次重新启用的已退役编号并移除旧墓碑；未被显式列入 `reuse` 的子编号墓碑必须保留。 |
| `drop` | 彻底移除编号且不留墓碑（`drop = ["XX-07"]` 会一并移除其下全部子命题与墓碑；也可对既有墓碑执行 `drop` 并在同批次复用）。**仅限无实质科学内容的废条目**（如结论为 `True` 的空壳陈述）。 |
| `repoint` | 将未退役的本库子命题改指另一条**类型严格相同**的 Lean 声明（例如删除组装模块中的包装定理后写 `repoint = {"XX-07.3" = "Coelestis.Dir.original_name"}`）。编号、父理论、种类、来源与文件保持不变，且目标声明不得已归属其他编号。重指向前必须在 Lean 中核实类型一致；凡陈述有变动仍须分配新编号。 |

每次迁移须同步更新全仓引用（目录关系、`depends`、`crosslist`、`extensions`、`ref_roles`、`catalog/explain/`、`concepts/*.toml`、双树 Lean 文档注释及 `site/js/` 手写映射），严禁将 `reviewed` 审核签名转移到不同内容上。

### 核查命令

```sh
python3 scripts/check_proposition_history.py --base HEAD
python3 scripts/check_catalog.py
python3 -m unittest discover -s tests -p 'test_proposition_history.py'
```
