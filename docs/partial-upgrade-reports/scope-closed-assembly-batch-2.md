# Scope-closed assembly batch 2

日期：2026-12-20。该批次复核了 GR-27、AC-16、MR-15 和 CD-11，并检查已有 child 是否应重复创建。

| 父条目 | 现有 child | 本批次决定 | 验证状态 |
|---|---|---|---|
| AC-16 | AC-41 / AC-41.1 | 已有条件性 polytropic Bondi assembly，不重复创建 | targeted Lean build 与本机 unsandboxed comparator accepted |
| MR-15 | MR-45 / MR-45.1 | 已有 finite-cutoff bounded-window assembly，不重复创建 | test 修复后定向构建与本机 unsandboxed comparator accepted |
| CD-11 | CD-94 / CD-94.1，另有 CD-56 | 已有 complete-positive Tasaki one-hole specialization，不重复创建 | 现有 child 定向构建与本机 unsandboxed comparator accepted |
| GR-27 | 尚无独立 child | 仅完成 prescribed null-cut transport scope freeze，暂不入库 | 并行未跟踪文件未闭合，未声称验证通过 |

## 父条目与 child 的终态规则

当前四个父条目仍保持 `proved-partial`。现有 child 只覆盖有限、条件或离散特例，不能替代父命题。

只有当父条目的完整 statement、proof、test 和 comparator 都通过后，才会执行以下迁移：

1. 父条目升级为 `proved`，保留完整的命题级 provenance。
2. 对被父命题完全包含且不再具有独立科学边界的 child，建立 recorded migration。
3. child 不直接删除，而是以 `retired=true` tombstone 保留原 ID、原因和替代父条目。
4. 仍有独立有限范围、独立假设或下游依赖的 child 继续保留，并作为父条目的可追溯分解。

因此，本批没有删除 AC-41、MR-45 或 CD-94，也没有把它们错误地当成 AC-16、MR-15 或 CD-11 的完整证明。
