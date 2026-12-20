# Partial 全量审计汇总

审计日期：2026-12-20。三组报告分别覆盖当前工作树中 partial 条目的排序区间。由于工作树存在并行改动，数字以各报告启动时的 live catalogue 为准，不能直接替代提交快照。

## 结论

本轮已逐条审计 114 个条目。当前 live catalogue 共 242 个 partial，仍有 128 个未纳入这三份区间报告。对已审计的 114 个条目，本轮没有发现可以仅凭现有证据直接把父条目升级为 `full` 的记录。已有上游形式化通常只覆盖父理论的有限、局部或条件版本。正确处理是保留父条目的 `partial`，登记精确 proposition mapping，并在需要时新增范围诚实的 child entry。

| 分流 | 结论 |
|---|---|
| 可直接 import 并视为完整 | **0**。未发现与父条目 scope 完全一致的上游声明。 |
| import 后仍保持 partial | **主要类别**。已有上游声明可以复用，但仍有范围、假设、组装或物理推导缺口。 |
| 需要 GPT-6.2 Sol medium 补证明 | **少数明确缺口**，包括 GR-16、MD-10 等。其余条目需先完成 scope freeze 和覆盖矩阵，不能仅凭标题派证明任务。 |
| 信息不足/需人工确认 | 报告中单独标记，不能自动导入或攻坚。 |

## 覆盖范围

- Audit A：35 条（AC-07–DF-14）
- Audit B：47 条（DF-15–MR-13）
- Audit C：32 条（MR-15–QF-11）
- 尚未审计：128 条（其余 ID）

## 三组报告

- [full-audit-a.md](full-audit-a.md)
- [full-audit-b.md](full-audit-b.md)
- [full-audit-c.md](full-audit-c.md)

## 处理规则

1. 有 exact upstream declaration 且假设、量词、定义和结论逐项一致时，走 `imported` admission。
2. 上游只覆盖局部版本时，保留父条目的 `partial`，并记录 `from`、`file`、source locator 和 proposition mapping。
3. 没有可复用声明时，才把明确的最短缺口交给 GPT-6.2 Sol medium。
4. 编译、比较器和来源核对没有通过前，不更新为 `proved` 或 `full`。
5. 本轮不修改 catalogue、Lean、快照或作者署名。

## 剩余条目审计

随后审计的剩余 126 个条目分为三组：

- [full-audit-remaining-a.md](full-audit-remaining-a.md)：42 条，0 个可直接 import，4 个导入后仍 partial，36 个需要 Sol 补证明。
- [full-audit-remaining-b.md](full-audit-remaining-b.md)：42 条，0 个可直接升级为 full。多数是局部/条件 import，QF-20–33、QI-125 等仍需本地补证明。
- [full-audit-remaining-c.md](full-audit-remaining-c.md)：42 条，37 个已有 vendor 上游来源但仍是 partial，5 个是本地受限构造。没有可直接升级为完整 parent 的条目。

因此，当前审计覆盖的 240 个条目中，**没有发现可以直接升级为 full 的父条目**。上游来源应优先用于 import admission，但只要 scope 不完整，父条目仍保持 partial。剩余统计出现 240 而非 242，是由于报告生成期间两个条目在并行工作树中发生了范围变化，后续应以干净提交快照重新计数。
