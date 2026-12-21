# Scope-closed assembly batch 4

日期：2026-12-20。本批按“先检查已有 child，再攻坚”的规则复核 EL-10、QD-11 和 CM-25。

| 父条目 | 已有 child / assembly | 决定 | 验证状态 |
|---|---|---|---|
| EL-10 | EL-76 | 不重复登记 | 三件套定向 Lean 检查通过；本机 comparator 本轮未获得新的 accepted 收据 |
| QD-11 | QD-31、QD-35、QD-36、QD-37、QD-39、QD-40、QD-17 | 不重复登记 | 现有有限 Magnus 结果已覆盖可安全拆分的范围；catalog check 通过 |
| CM-25 | CM-62、ProductDarboux、MoserDarbouxAssembly、MoserParentAssembly | 不重复登记 | 相关 statement/proof/test 定向 Lean 检查通过；本机 comparator 与目录检查需在 Python 3.11 环境复跑 |

## 结论

三个父条目继续保持 `proved-partial`。已有 child 具有独立的有限或局部范围，不能因为它们与父条目相关就删除，也不能当作父条目完整证明。没有新增理论编号、命题编号或 proof-queue promotion。

本批新增的 scope freeze 报告：

- `scope-closed-EL-10.md`
- `scope-closed-QD-11.md`
- `scope-closed-CM-25.md`

下一步应优先补齐 EL-76、CM-62 的 comparator 收据，并在并行文件稳定后继续寻找真正没有现成 child 的 partial。无新的 accepted comparator 收据时，不改变目录状态。
