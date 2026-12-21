# Scope-closed assembly batch

日期：2026-12-20。该批次将 FL-06、PS-15、PL-11 和 BS-20 按统一的 scope-closed assembly 流程推进，但四个科学命题保持独立。

| 父条目 | Child | 范围 | 本地状态 |
|---|---|---|---|
| FL-06 | FL-59 / FL-59.1 | 给定 Cartesian Stokes 球场的平衡、不可压、无滑移和牵引积分 | Lean build 通过，本地 unsandboxed comparator accepted |
| PS-15 | PS-145 / PS-145.1 | 零梯度常 director 在 Cartesian box 上的 saddle-splay flux | 三件套、Lean 定向检查与本地 unsandboxed comparator accepted |
| PL-11 | PL-81 / PL-81.1 | 条件性局部 Grad–Shafranov flux-function assembly | statement/proof/test、Lean 定向检查与本地 unsandboxed comparator accepted |
| BS-20 | BS-57 | 有限维非简并基态的 Nielsen–Martin stress identity | proof/test build 通过，本地 unsandboxed comparator accepted |

所有父条目继续保持 partial。child 不覆盖一般域、连续极限、唯一性、全局构造或原始理论中的其他未证明部分。Linux sandbox 是独立复验，不影响本地 batch admission。四个本地 comparator 均已 accepted，Linux sandbox 记录仍待后续复验。
