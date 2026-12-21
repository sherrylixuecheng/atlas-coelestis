# Scope-closed assembly batch 3

日期：2026-12-20。本批按“先检查已有 child，再决定是否攻坚”的规则复核 QI-125、EA-14 和 MK-12。

| 父条目 | 已有 child / assembly | 决定 | 原因 |
|---|---|---|---|
| QI-125 | QI-137 | 不重复登记 | QI-137 已覆盖有限 row-echelon stabilizer tableau、容量界和测试。任意 tableau、完整 Gottesman–Knill 算法范围及 bit-complexity 仍未覆盖。 |
| EA-14 | EshelbyEllipsoidFiniteModelAssembly、ParentFiniteModel | 暂缓登记 | 已有有限轴对齐椭球显式模型，但共享 Elasticity、catalog 和 root imports 正在并行修改。该模型也不等于一般无限域 Eshelby 定理。 |
| MK-12 | MK-23、MK-27、MK-36、MK-37、MK-38、MK-48 及 ParentAssembly | 暂缓登记 | 已有有限球形和给定谱结果，但 ParentAssembly 测试不足以形成独立 scope-closed admission。并行工作树未稳定。 |

## 终态处理

本批没有新增理论编号、命题编号或 proof-queue promotion。QI-125、EA-14 和 MK-12 继续保持 `proved-partial`。已有 child 按独立范围规则保留，不能因为它们与父项相关就删除或当作父项完整证明。

每个候选的 scope freeze 与 coverage matrix 分别记录在：

- `scope-closed-QI-125.md`
- `scope-closed-EA-14.md`
- `scope-closed-MK-12.md`

本批没有声称新的 Lean build 或 comparator 收据。后续应在并行文件稳定后，优先验证 EA-14 的有限椭球 assembly 和 MK-12 的 ParentAssembly；若验证通过，再判断是否需要独立 child。若现有 child 已完全覆盖目标，则继续复用，不新建重复条目。
