# Consolidating Lean modules · 合并检查

[中文](#zh) · [English](#en)

<a id="en"></a>

## Decide from the argument

Read both statements, proofs and tests. Write down what the reader gains by seeing them
together. A parameter integral and the removal of its regulator can share a file while
keeping separate conclusions. A general Clifford trace identity may merit its own file if
combining it with a concrete representation forces all users to import that representation.

- Trace direct imports in all three trees, then follow downstream imports and search for
  qualified and unqualified uses of the declarations. Check notation, instances, attributes
  and transitive imports before declaring a dependency unused. Record uncertainty explicitly.
- Check shared foundations, different physical regimes, incompatible imports, cycles and
  independent editing or build costs. Do not use a line count or a single caller as a threshold.
- For each candidate report the proposed survivor, the scientific reason, the affected
  consumers and any reason to defer. A review request ends here.

## Preserve the contract when authorized

1. Check live claims and local changes. Save the current working copies outside the repository,
   including untracked files. Compare again immediately before writing. Skip a conflicting pair
   and continue on independent pairs. Leave other sessions' staged changes alone.
2. Compare the union of fully qualified names, signatures, section variables, definitions,
   proofs and test examples against the result. Preserve the original scientific limitations
   and authors, including unknowns. The merge worker does not become the proof author.
3. Move proof, statement and test together. Use local sections for differing opens and options.
   Imports and global attributes can still change elaboration. In particular, inspect the
   actual output of `simp` before sending it to an arithmetic tactic.
4. Update affected imports, roots, catalogue paths and local handoff links. Preserve historical
   labels, IDs, review state and coverage. Keep Statements independent of proofs. If an old
   path is a published interface, resolve compatibility before removing it.
5. Screen each surviving trio with `verify_module.py --static`. Check old paths and cycles,
   then run catalogue and numbering checks. Report deferred generated references separately.
6. When authorized, use the shared slots to build each trio and affected consumers, check
   axioms and run applicable registered comparators. If checks are deferred, hand off exact
   targets. Keep original goals when repairing regressions. Report any changes beyond moving
   code, and never claim faster builds without a measurement.

---

<a id="zh"></a>

## 何时合并 Lean 模块

### 先看论证关系

读完两组陈述、证明和测试，说明放在一起能让读者看清什么。带参数的积分及其调节项的消去，可以同处一份文件、保留两项结论。如果把一般 Clifford 迹恒等式与某个具体表示放在一起会迫使所有使用者都导入该表示，就有理由分开。

- 从三棵目录树的直接导入追到下游，检索带或不带命名空间的用法。判定依赖无用前检查记号、实例、属性和传递导入，说明尚未排除的可能。
- 比较共用基础、适用的物理条件、导入冲突、循环依赖、独立编辑与构建成本。不要只凭行数或调用者数量决定。
- 逐项列出建议保留的模块、科学理由、受影响的使用者和暂缓原因。只读审查到此为止。

### 获得授权后如何保持接口不变

1. 查阅最新认领和本地改动，把包括未跟踪文件在内的工作副本备份到仓库外。写入前再比较一次。有冲突的组合先跳过，继续处理互不依赖的组合，不动其他会话的暂存内容。
2. 用原来两份文件的全部限定名、签名、节变量、定义、证明和测试用例核对合并结果。保持科学边界和原署名，未知作者仍记未知。合并者不能因此署名为证明作者。
3. 同步移动证明、陈述和测试。用局部节隔离不同的 `open` 和选项。导入和全局属性仍可能影响 Lean 对表达式的解析，尤其要在调用算术策略前检查 `simp` 的实际结果。
4. 同步受影响的导入、根文件、目录路径和本地交接链接。保留历史标记、编号、审核状态和覆盖范围。陈述须独立于证明。若旧路径属于公开接口，先处理兼容性。
5. 对每组保留的三个文件运行 `verify_module.py --static`，检查旧路径和环路，再核查目录和编号。另列尚未更新的生成文件引用。
6. 获授权后使用共享构建槽验证三份文件和下游模块，检查公理并运行适用的已登记比较器。暂缓时交接精确目标。修复回归需保持原目标，说明移动之外的修改。没有测量依据时不要声称构建加快。
