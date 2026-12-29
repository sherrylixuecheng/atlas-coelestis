# 参与共建 Atlas Coelestis（天穹图谱）

[English](../../CONTRIBUTING.md) · [文档索引](../README.md)

无需会写 Lean。核对原文、指出缺少的假设、改进讲解或无障碍体验都能帮助读者复查结果。

## 四扇入口

- **科学与教育**——审视形式化陈述是否忠实刻画了物理设定，对照原始论文核查引文，完善 `catalog/explain/` 中的中英文讲解，或补充恰当的算例与反例。请始终分清三个层次：教材里的一般性叙述、特定条件下的有限维/简化模型，以及尚未解决的开放科学问题。
- **形式化证明**——动笔写新代码前，请先检索[理论目录](../../catalog/)、[形式化工作普查](../generated/census.md)、[引入说明](../imports.md)与 `vendor/`。若其他开源项目已有许可证兼容的合适证明，应完整保留原作者署名并直接复用，而非重写一遍算作新成果。运行 `python3 scripts/graph.py ready` 可查看前置条件已就绪的待证条目。
- **知识图谱**——核对源码声明位置，或提出有据可查的理论及子命题关系（`depends`、`generalizes`、`approximates`、`equivalent`）。注意区分概念上的主题相近与严格的 Lean 证明依赖。
- **网站、设计与文档**——改进导航交互、键盘与读屏无障碍体验、视觉细节、双语翻译或新手引导。动工前可先翻阅[视觉设计规范](../design/visual-design-system.md)与[网站指南](../../site/README.md)。

首次参与可按[双语手册](../../skills/atlas-lean/README.md)对读声明并运行静态检查。协作构建和入库见[技能指令](../../skills/atlas-lean/SKILL.md)。

大改动先用 Issue 或 Discussion 协调，小修可直接提 PR。需要早期反馈时可提草稿 PR。请列出问题、改动、已做和待做的检查，并附目录编号或文献。

## 补证明与提交反例

认领前核对[本地证明队列](../local-proof-backlog.md)，按 [Atlas 维护流程](../../skills/atlas-lean-maintenance/SKILL.md) 查找已有结果并协调分工。

- 对 `proved-partial` 父条目，列出已覆盖的子命题、缺失的推导和仍需保留的假设。复用外部证明时记录仓库、固定版本、许可证、声明与验证状态。增加子命题不会自动完成父条目。
- 对 `key-step-assumed`，写清准备消去的条件及推出该条件的更基础前提。若仅覆盖特例，保留原命题并独立陈述特例。
- 反例需写出要反驳的精确命题、具体见证、其余前提的证明和失败的结论。若只反驳删除某个假设后的加强版，请标明原命题仍成立。数值实验可作为线索。
- 用 `ref_roles` 记录文献角色、位置和支持范围，必要时限定到具体命题。背景引用不代表原文已经证明相同结论。

## 寻找已有的 Lean 成果

先读[普查指南](../../scripts/survey/README-sweep.md)。查看新发行版用[增量检查](../../scripts/survey/README-sweep.md#release-monitor)，目录有变动时用 `--refresh` 离线比对，需要重新检索 GitHub 时用 `--full`。 增量检查只标记需审核的变动；项目不会自动安装定时任务。

从普查输出的 `screen.csv` 定位仓库，再从 Lean 源码选择待复验声明。对照固定版本的源码核实假设、结论与适用范围，再查目录中是否已有相同结果。确认许可允许复用后，按[引入流程](../../scripts/survey/ADMISSION.md)准备和验证改动。人工科学审核另行记录。

## 科学与 Lean 准入规范

1. **写明所证的具体版本。** 清晰记录数学设定、定义、显式物理假设、核心结论，以及尚未覆盖的边界。`ref` 中的每一条文献都必须在 `catalog/refs/` 中登记并经 DOI、arXiv 或 ISBN 核实，绝不凭记忆引用。
2. **命题、测试与证明三者分离。**
   - 待审阅的形式化陈述放入 `CoelestisStatements/`（仅此处允许用 `sorry` 占位）；
   - 在 `CoelestisTest/` 中同步提供至少一个假设非空见证（证明各前提可以同时满足）与一个已知特例检验。汇总类模块（文件名含 `Assembly`、`ScopeClosed` 或 `Parent`）不必单独写测试；不得添加 `example : True` 或 `(0 : ℝ) = 0` 这类空洞测试；
    - 完整证明放入同路径的 `Coelestis/` 模块（供双树共用的无 `sorry` 定义放入 `CoelestisShared/`），并在根 `.lean` 文件中挂载导入。全库严禁新增任何自定义 `axiom`。
3. **尊重署名并记录编号变更。** 如实填写 `contribution` 以及引用外部开源项目时的 `from`。正式目录中的 `by` 字段受 `check_catalog.py` 约束，当前仅登记受控验证流水线的模型白名单（新本地证明限 `Claude Opus 5.5 medium` 或 `GPT-6.2 Sol medium`，保留既有署名，不从认领或验证推断作者；见 [AGENTS.md](../../AGENTS.md#admitting-a-theorem)）。外部贡献者提交人类手写证明或 AI 协助的 PR 时，请在提交说明中据实写明作者及已确认的模型与推理档位，由维护者审核入库时统一登记署名并扩展白名单。数据库整理阶段允许通过[编号迁移记录](../numbering.md)调整理论和子命题编号、补用退役空位。正式冻结后编号永久保留；退役条目须保留墓碑记录（tombstone），子命题间的 `depends` 仅在实际证明确有依赖时填写。
4. **严格区分机器核验与人工科学审阅。** Lean 内核只担保「证明严格推出了写下的形式化命题」；至于这条命题是否忠实表达了物理理论，必须由研究者对照原始文献独立审阅，并单独记录于 `reviewed`。`status = "proved"`、本机编译通过或 AI 工作记录均不代表通过科学审阅。若有范围收窄或附加条件，须在条目中如实写明。

完整的准入细则与暂行入库说明见 [AGENTS.md](../../AGENTS.md#admitting-a-theorem)。引入第三方开源 Lean 代码至 `vendor/` 时，须完整保留原项目的许可证与版权声明，并在该库的 `PORTING.md` 中逐笔记录移植修改（详见[引入说明](../imports.md)与[来源规范](../provenance.md)）。

## 按改动运行核查

按[环境与检查](../setup.md)配置 Python 3.11+ 和固定版本的 Lean，在仓库根目录按下表核验。分别报告本机、CI 和 Linux 沙箱结果。运行 `scripts/check.sh` 前，请确认能核对并保留站点、普查和进度文件的变动。

请在具有完整 Git 历史的工作副本中运行 `python3 scripts/export_editions.py` 刷新版本记录。文献变更也可能影响中英文 README、站点数据与合集。检查并一同提交相关生成文件，再次运行生成器确认无新增差异。普通推送到 main 会运行轻量 CI。全量 Lean 构建和沙箱 comparator 需单独触发。

| 改动范围 | 需运行的检查与注意事项 |
|---|---|
| 目录、双语讲解或文献记录 | 运行 `python3 scripts/check_catalog.py` 与 `python3 scripts/check_proposition_history.py --base HEAD`。运行 `bash scripts/check.sh` 会同步刷新生成的网站数据与部分文档，提交前请核查 `git diff`。 |
| Lean 命题、测试或证明 | 编译对应的 `CoelestisStatements/`、`CoelestisTest/`、`Coelestis/` 与 `CoelestisShared/` 模块，并在装有 `bubblewrap` 的 Linux 环境中运行 `python3 scripts/comparator.py --run <ID>`。macOS 下的 `--no-sandbox` 便于本地开发自查，但不能替代最终的沙箱准入核验。`bash scripts/check.sh --lean` 会执行完整编译与比较器检查（运行前请先读[环境与检查](../setup.md)）。 |
| 星图前端（`site/`） | 运行 `python3 scripts/export_sky.py` 与 `python3 scripts/check_site_data.py`，并在本地浏览器打开对应页面，确认布局、键盘与触屏交互正常，且浏览器控制台无报错。 |

**日常维护守则：**
- 切勿手工编辑自动生成的文件（如 `site/*.json`、`site/*.gz`、`census/sources.json`、`docs/generated/*.md`、`docs/linux-comparator-receipts.md`、`docs/assets/*.svg`），请修改源数据后重跑生成脚本；
- 生成证明内部快照耗时较长，若多人/多任务并行推进，请先协调再刷新，避免覆盖他人的进行中产物；
- 切勿提交本地临时协作记录、密钥、`.lake/` 缓存或编译日志；
- 如需调整 55 个研究方向的分类体系（`ROADMAP.md`）或升级第三方库固定版本，请先与维护者沟通。

## 同行之道

审阅时请指出具体假设、模型或推导步骤的问题，尊重作者和进行中的工作。及早沟通分歧，明确标注尚未验证的结果。
