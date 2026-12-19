# Lean import audit · 导入复验

[中文](#zh) · [English](#en)

<a id="en"></a>

For each candidate record the imported module, the importing file, the actual consumers,
the proposed replacement and the verification result. Keep the original working copies
outside the checkout. Respect active claims and any build deferral.

From the checkout root run `python3.11 -B skills/atlas-lean/scripts/audit_imports.py`.
It prints JSON without running Lean. Counts include the four entry points when present.
Check `duplicate` and `missing` first. In `statement_boundary` the last flag means the
provider has a detectable theorem or lemma. Inspect shared definitions separately.
`alternate_path` shows reachability, not redundancy. Keep direct imports of APIs in use.
`no_name_hit` lists proof edges and possible downstream users. `indirect_use` identifies
local prerequisites whose names occur in the caller and whose import paths would all
disappear on deletion. Check Mathlib and implicit dependencies even for an empty list.
`split_review` ranks same-draft pairs by combined lines, excluding
other direct clients except the provider's own test and entry points. Apply the scientific
boundaries in [consolidation](consolidation.md) before recommending any merge. This lexical
screen can miss syntax extensions, generated names and re-exports. Never auto-edit from it.

## Locate the dependency

1. Inspect proof, statement and test imports. Follow reverse imports transitively. Search
   for qualified and unqualified declarations, notation, instances, attributes and tactics.
   A missing name in the immediate caller is a lead, never proof of redundancy.
2. Identify which module supplies each required declaration. A file can need a definition
   without using the stronger theorem that happens to import it. Prefer the defining module.
   If a removed parent supplied Mathlib, check which Mathlib modules are actually needed.
   A successful blanket Mathlib import does not establish minimality or faster builds.
3. Check consumers farther down the chain. For example, a leakage estimate can use only a
   matrix definition while a later strict bound uses determinant positivity. Import the
   definition at the estimate and the determinant theorem at the strict bound. Check for
   cycles and preserve intentional public re-exports.

## Test the change

- If compilation is authorized, compare the unchanged file and a temporary copy with only
  the candidate import removed, using the same checkout, toolchain and shared slot runner.
  If deletion fails, try the direct provider. A failure on the unchanged control is a
  separate finding. Recheck missing or stale dependency artifacts before blaming source.
- Classify each edge as **remove**, **replace**, **move to consumers**, **retain** or
  **unresolved**. Give the first diagnostic or the declaration justifying the decision.
  A read-only review stops here. Report static-only findings as provisional.
- For authorized edits, recheck the working copies before writing. Mirror local dependencies
  on the statement side without importing proofs there. Preserve theorem types, tests,
  authorship, IDs and scientific coverage. Do not infer catalogue edges from Lean imports.
- Run static screens, then targeted builds of each changed trio and its affected consumers
  in the checkout through the shared slots. A test importing an old compiled module cannot
  validate a modified temporary proof. Check axioms and applicable comparator gates separately.
  Recheck for concurrent changes before reporting success. List deferred checks explicitly.

---

<a id="zh"></a>

## 复验 Lean 导入

每条候选记录被导入的模块、导入方、实际使用者、拟替代项和验证结果。把原工作副本保存在仓库外，遵守正在生效的认领和暂缓构建安排。

在仓库根目录执行 `python3.11 -B skills/atlas-lean/scripts/audit_imports.py`。脚本输出 JSON，不启动 Lean。存在的四个入口文件计入统计。

- 先看 `duplicate` 和 `missing`。在 `statement_boundary` 中，末项标明提供方能否检测到定理或引理。共享定义需要另查。
- `alternate_path` 说明仍有路径可达。若使用了某个模块的接口，保留直接导入。
- `no_name_hit` 列出证明依赖和可能的下游使用者。`indirect_use` 找出调用方提到、但删边后将失去全部导入路径的本地前提。即使列表为空，也要检查 Mathlib 和隐式依赖。
- `split_review` 按合计行数排列属于同一草稿的模块对。除提供方自己的测试和入口文件外，有其他直接使用者的组合不列入。建议合并前先查[科学边界](consolidation.md#zh)。词法检查可能漏掉语法扩展、生成名称和重新导出的声明，禁止据此自动修改。

### 定位依赖

1. 从证明、陈述和测试的导入开始，沿反向导入追到下游。检索完整名称、短名称、记号、实例、属性和策略。直接调用者没写出名字只是一条线索。
2. 查清每项声明来自哪里。文件也许只需要定义，无须导入恰好引用它的更强定理。优先直接导入定义所在模块。若被移除的上层模块引入了 Mathlib，要查明实际需要哪些模块。整库导入后编译成功也不能证明依赖最少或构建更快。
3. 继续检查更远的使用者。例如泄漏估计只需矩阵定义，随后证明严格界才用行列式正性。可在前者导入定义，在后者导入正性定理。检查循环依赖并保留有意提供的公开转导出。

### 检验修改

- 若允许编译，在同一工作区、工具链和共享构建槽下，比较未改动的文件和仅删去候选导入的临时副本。删除后失败，可尝试直接导入提供方。对照组本身若失败，单独记录。判断源码有误前先排查依赖产物缺失或过期。
- 将每条边归为删除、替换、移至使用方、保留或未决，附首条诊断或支持判断的声明。只读审查到此结束，仅有静态证据时注明暂定。
- 获准编辑后，写入前再核对工作副本。陈述侧同步本地依赖，但不得引入证明。保留定理类型、测试、署名、编号和科学范围，不从 Lean 导入推断目录关系。
- 先静态检查，再通过共享槽在工作区定向构建修改后的三份文件及受影响的下游模块。引用旧编译产物的测试无法验证临时改动。分别检查公理和适用的比较器。汇报前确认并行改动，明确列出暂缓的检查。
