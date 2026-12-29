# Literature discovery and verification

[中文](#zh) · [English](#en)

<a id="en"></a>

Search by publication and review each proposition separately. One work may support several claims, and a claim may need several sources. The discovery tools leave the catalogue and review decisions unchanged.

## Admission criteria

1. **Scientific context.** Identify the physical quantity, chemical system, material property or quantum information task that gives the result meaning.
2. **Source.** Trace the claim to a paper, book or authoritative review. Record authors, year, title, identifier and version. Read the cited passage before assigning credit.
3. **Statement.** Specify objects, quantifiers, parameters and equality conditions. Distinguish a theorem from a model assumption, empirical law or numerical observation.
4. **Scope.** Give units, normalization, boundary and initial conditions, approximations and exclusions. Separate inputs from conclusions.
5. **Overlap.** Compare the catalogue, vendored code, [imports](../docs/imports.md), [census](../docs/generated/census.md) and Mathlib. Reuse equivalent results. Describe what changes in a special case, generalization or approximation.
6. **Evidence.** Record the relevant page, equation or theorem, any extra derivation, corrections and unresolved gaps. Defer unsupported claims. Keep Lean readiness separate from the human decision, reviewer, date and rationale.

| Type | Decisive conditions to state |
|---|---|
| Law or theorem | Model and explicit hypotheses under which the relation holds |
| Criterion | Necessary, sufficient or necessary-and-sufficient conditions, and each direction |
| Bound or identity | Object bounded, direction, constants and equality conditions |
| Existence or uniqueness | Solution space, boundary conditions and scope of uniqueness |
| Evolution or conservation | Evolution rule, conserved quantities and time interval of validity |
| Model correspondence | Map between the two formulations and preserved quantities |
| Approximation or limit | Limiting parameter, convergence mode or error bound, and validity regime |
| Counterexample or limitation | Claim refuted, satisfied hypotheses and explicit counterexample |

For example, [PL-02](../catalog/45_Plasma.toml) distinguishes a screening length derived under linearization from a planar exponential solution. The [three-dimensional point-charge result](../Coelestis/Plasma/DebyeYukawa.lean) has a different geometry. Check the exact equation in the source before crediting either result.

## Reference queue and search

Run from the repository root with Python 3.11 or newer.

```sh
python3 scripts/literature/queue_refs.py
python3 scripts/literature/run.py search 'Density-Functional Theory for Fractional Particle Number: Derivative Discontinuities of the Energy' --provider crossref --limit 3
python3 scripts/literature/run.py search 'Fractional spins and static correlation error in density functional theory' --provider openalex --limit 2
python3 scripts/literature/run.py search 'id:0805.1724' --provider arxiv --limit 1
python3 scripts/literature/run.py citations W2065832042 --relation references --limit 2
python3 scripts/literature/run.py citations W2065832042 --relation cited_by --limit 2
python3 scripts/literature/run.py merge build/literature/*.json > build/literature-report.json
python3 scripts/literature/verify.py
```

The queue command overwrites the three local lists in `build/reference-queue/`. It finds missing `ref` fields. Recheck the current entry before editing and keep notes separately. Search sends queries to the selected provider. Use `OPENALEX_API_KEY` if required. Space arXiv calls at least three seconds apart. Save old caches before using `--refresh`.

Merge reads local caches. Citation edges point from citing to cited works. Check conflicting identifiers, title matches, corrections and retractions manually. An empty match cannot establish novelty.

Offline verification reads local records in `literature/reviews/`. Inspect `pending.json` and `lean-files.json` in the queue directory. Unmatched identifiers are leads for review. A file may contain several results with different sources.

## Citation roles

Use API metadata for keys in `catalog/refs/<catalogue stem>.bib`. Choose `original`, `proof`, `model`, `derivation`, `conjecture`, `background` or `formalization` for the specific use of each work. Leave unknown roles unclassified.

```toml
ref = ["cao2022matrixproduct"]
ref_roles = [
  { key = "cao2022matrixproduct", role = "conjecture", locator = "arXiv:2012.15691v2, p. 25, Problem 5.2(b)", scope = "The paper poses the question. QI-49.1 treats the reversal-matrix case for 2 ≤ s ≤ q.", propositions = ["QI-49.1"] }
]
```

Use `ref` for unique bibliography keys. Each optional `ref_roles` record needs a listed key, one role, a passage or software locator, and a scope note. Omit `propositions` for theory-level context. A list narrows the link to active or explicitly cross-listed propositions. A citation alone does not establish who first discovered a theory or whether its Lean statement has passed review. Keep `from`, `by` and `reviewed` independent.

Run `python3 scripts/check_catalog.py` and then `python3 scripts/export_sky.py`. See [provenance](../docs/provenance.md) for attribution and review rules.

---

<a id="zh"></a>

## 中文说明：文献发现与核验

按出版物检索，逐命题审查。一项工作可以支持多个主张，一个主张也可能需要多个来源。发现工具不改变目录及审核决定。

### 入库标准

1. **科学背景。** 明确赋予结果意义的物理量、化学体系、材料性质或量子信息任务。
2. **来源。** 追溯到论文、书籍或权威综述，登记作者、年份、标题、标识和版本。署名归属前阅读引用段落。
3. **陈述。** 明确对象、量词、参数及等号条件，区分定理、模型假设、经验定律和数值观察。
4. **范围。** 给出单位、归一化、边界及初始条件、近似和不覆盖部分，区分输入与结论。
5. **重叠。** 比较目录、已引入代码、[导入记录](../docs/imports.md)、[普查](../docs/generated/census.md)和 Mathlib。复用等价结果，说明特例、推广或近似改变了什么。
6. **证据。** 登记相关页码、公式或定理、额外推导、勘误和未解决缺口。证据不足的主张暂缓；Lean 就绪情况与人工决定、审核人、日期和理由分开。

| 类型 | 选取时应写明的决定性条件 |
|---|---|
| 定律或定理 | 关系成立所依赖的模型与显式前提 |
| 判据 | 必要、充分或充要条件，以及各蕴涵方向 |
| 界或恒等式 | 被界定对象、方向、常数与取等条件 |
| 存在性或唯一性 | 解空间、边界条件与唯一性范围 |
| 演化或守恒 | 演化规则、守恒量与有效时间区间 |
| 模型对应 | 两种表述间的映射及其保持的物理量 |
| 近似或极限 | 极限参数、收敛方式或误差界，以及适用区域 |
| 反例或边界 | 被排除的主张、已满足的前提与明确反例 |

例如，[PL-02](../catalog/45_Plasma.toml)区分线性化下导出的屏蔽长度与平面指数解。[三维点电荷结果](../Coelestis/Plasma/DebyeYukawa.lean)使用不同几何。归属任一结果前，核对来源中的确切方程。

### 参考文献队列与检索

在仓库根目录使用 Python 3.11 或更新版本运行上方命令块。它依次展示队列生成、Crossref/OpenAlex/arXiv 检索、参考文献及被引关系查询、缓存合并与离线核验。

队列命令会覆盖 `build/reference-queue/` 中三份本地清单，查找缺失的 `ref`。编辑前重读当前条目，笔记另存。检索将查询发送给所选提供方；需要时使用 `OPENALEX_API_KEY`。arXiv 请求至少间隔三秒。使用 `--refresh` 前保存旧缓存。

合并读取本地缓存。引用边由引用作品指向被引作品。标识冲突、标题匹配、勘误和撤稿需人工检查。未匹配到结果不能证明新颖性。

离线核验读取 `literature/reviews/` 的本地记录。检查队列目录中的 `pending.json` 和 `lean-files.json`；未匹配的标识是待审线索。一份文件可能含有来源不同的多个结果。

### 引用角色

`catalog/refs/<catalogue stem>.bib` 中的键使用 API 元数据。按每项工作的具体用途选择 `original`、`proof`、`model`、`derivation`、`conjecture`、`background` 或 `formalization`；未知角色不分类。上方 TOML 示例以 `conjecture` 说明论文提出问题，而 QI-49.1 处理 `2 ≤ s ≤ q` 的反转矩阵情形。

`ref` 保存唯一的文献键。每条可选 `ref_roles` 记录须使用已列出的键，包含一个角色、文段或软件定位及范围说明。理论层面的背景不填 `propositions`；填写列表则将关联限定为有效或明确交叉列出的命题。引用本身不能证明谁最先发现某理论，也不能证明 Lean 陈述通过审核。`from`、`by`、`reviewed` 独立维护。

运行 `python3 scripts/check_catalog.py`，再运行 `python3 scripts/export_sky.py`。署名与审核规则见[来源追踪](../docs/provenance.md)。
