# Proved-partial 收束汇总

日期：2026-12-20。86 个 `proved-partial` 已完成终态分类。分类不会自动改变父条目状态，所有父条目继续保留 `proved-partial`，直到 child 的 statement、proof、test、构建、comparator 和科学审核门槛完成。

## 终态分流

| 路径 | 数量/范围 | 处理 |
|---|---|---|
| 已有或可形成 scope-closed child | 重点包括 QF-07、QF-11、QF-24、QF-25、PP-14、PP-24、FL-06、PS-15、PL-11、BS-20、AC-16、MR-15、CD-11、PS-11、PS-21 | 登记独立 child，父条目保持 partial |
| 冻结为 proved-partial | 其余大多数条目 | 明确已覆盖范围与缺口，移出重复攻坚队列 |
| 进一步 GPT-6.2 Sol medium | QI-125、SS-03、BS-16、EA-14、MK-12、MK-15 等明确且局部的缺口 | 只有缺口有限、依赖清楚时再派发 |

## 规则

- 已有局部证明不能升级父理论为 `proved`。
- child 只有在 scope freeze、coverage matrix、三件套文件、本机构建、允许公理和本地 unsandboxed comparator 均通过后才可登记。
- 仍缺连续极限、一般 PDE、物理推导、全局存在性或原始理论核心步骤的条目冻结为 partial。
- 不再为冻结条目重复创建相同范围的局部草稿。

详细报告：

- [proved-partial-closeout-a.md](proved-partial-closeout-a.md)
- [proved-partial-closeout-b.md](proved-partial-closeout-b.md)
- [proved-partial-closeout-c.md](proved-partial-closeout-c.md)
