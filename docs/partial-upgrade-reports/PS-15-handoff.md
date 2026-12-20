# PS-15 concurrent-edit handoff

本轮未修改 PS-15 的 catalogue、statement、proof 或 test 文件。

开始前检查发现仓库存在大量并发改动，且 PS-15 专属文件在检查期间仍有新写入：

- `docs/partial-upgrade-reports/PS-15.md` 为未跟踪文件，修改时间为 2026-12-20 02:24:06。
- `CoelestisStatements/SoftMatter/FrankSaddleSplayBoxZero.lean`、
  `Coelestis/SoftMatter/FrankSaddleSplayBoxZero.lean` 和
  `CoelestisTest/SoftMatter/FrankSaddleSplayBoxZero.lean` 均为未跟踪文件，
  修改时间约为 2026-12-20 02:24–02:26。
- `catalog/53_SoftMatter.toml` 同时存在其他条目的未提交改动，因此没有对该文件进行写入。

现有 PS-15 主组装 `Coelestis/SoftMatter/FrankEnergyAssembly.lean` 已包含有限维、无缺陷、非手性矩形盒版本的 `frank_energy_box`，其测试位于 `CoelestisTest/SoftMatter/FrankEnergyAssembly.lean`。原报告要求保持 PS-15 为 `proved-partial`，并在不暗示一般区域、缺陷或手性项的前提下记录版本化的有限矩形盒范围。

建议并发写入完成后，由同一作者整合 `FrankSaddleSplayBoxZero` 的 catalogue 注册与报告更新，确认其是否作为 PS-15 的独立支撑结果。该交接未运行 `lake build`、comparator 或快照生成。

## 未验证项目

- 新增 `FrankSaddleSplayBoxZero` 的 statement、proof 和 test 尚未构建验证。
- PS-15 catalogue 是否需要版本化 child 记录尚未修改或验证。
- 全局 catalogue、proof queue、根导入和沙箱回执均未触碰。

## 2026-12-20 02:30 再检查

PS-15 专属文件仍在并发写入窗口内，故本轮没有覆盖任何 statement、proof、test 或 catalogue 内容。检查到的最新修改时间为：

- `CoelestisStatements/SoftMatter/FrankSaddleSplayBoxZero.lean` 02:28:46
- `CoelestisTest/SoftMatter/FrankSaddleSplayBoxZero.lean` 02:27:50
- `Coelestis/SoftMatter/FrankSaddleSplayBoxZero.lean` 02:26:27

当前三文件的接口尚未闭合：statement 中 `frank_saddleSplay_box_flux_zero` 仍是完整矩形盒面通量等式，而 proof 中同名定理改成了带 `hN`、`hA` 假设的零体积分结论，test 也按后者调用。后续整合应由同一作者统一 theorem statement/proof/test，并明确只注册有限维 director-gradient、无缺陷、非手性、矩形区域 saddle-splay 通量的最小子结果。一般区域边界、缺陷和手性项继续留在 PS-15 范围外。未运行构建、comparator 或快照生成。
