# 参与共建 Atlas Coelestis（天穹图谱）

[English](../../CONTRIBUTING.md) · [文档索引](../README.md)

一张星图，是在众人的阅读、追问与连接中慢慢长成的。参与共建并不以会写 Lean 为前提：指出一条被省略的物理假设、对照原论文核实一处定理陈述、打磨一篇双语讲解，或是改善网页的无障碍体验，都是在让这张图谱更清晰、更经得起复查。

在物质科学里，厘清边界与完成证明同样重要。指出一处遗漏的前提，或发现某条形式化命题尚未完全覆盖物理原意，本身就是一等重要的科学贡献。

## 四扇入口

- **科学与教育**——审视形式化陈述是否忠实刻画了物理设定，对照原始论文核查引文，完善 `catalog/explain/` 中的中英文讲解，或补充恰当的算例与反例。请始终分清三个层次：教材里的一般性叙述、特定条件下的有限维/简化模型，以及尚未解决的开放科学问题。
- **形式化证明**——动笔写新代码前，请先检索[理论目录](../../catalog/)、[形式化工作普查](../generated/census.md)、[引入说明](../imports.md)与 `vendor/`。若其他开源项目已有许可证兼容的合适证明，应完整保留原作者署名并直接复用，而非重写一遍算作新成果。运行 `python3 scripts/graph.py ready` 可查看前置条件已就绪的待证条目。
- **知识图谱**——核对源码声明位置，或提出有据可查的理论及子命题关系（`depends`、`generalizes`、`approximates`、`equivalent`）。注意区分概念上的主题相近与严格的 Lean 证明依赖。
- **网站、设计与文档**——改进导航交互、键盘与读屏无障碍体验、视觉细节、双语翻译或新手引导。动工前可先翻阅[视觉设计规范](../design/visual-design-system.md)与[网站指南](../../site/README.md)。

第一次参与形式化，可以跟随 [atlas-lean 智能体技能（Agent Skill）的双语手册](../../skills/atlas-lean/README.md) 对读两条 Lean 声明，在本地做一次静态检查。协作构建与入库流程见[技能指令 SKILL.md](../../skills/atlas-lean/SKILL.md)。

幅度较大的改动建议先通过 Issue 或 Discussion 沟通范围；细节修正可直接提交 Pull Request；若希望尽早讨论思路，也非常欢迎先提交草稿 PR（Draft PR）。提交时请写明所解决的问题、具体改动、已运行的检查（以及尚未运行的检查），并附上对应的目录编号或文献出处。

## 补证明与提交反例

可从[本轮任务清单](../zhilong-partial-counterexamples.md)选题。先核对最新目录与进行中的工作，再按 [Atlas 维护流程](../../skills/atlas-lean-maintenance/SKILL.md) 查找现有结果。任务清单中的暂停构建要求仅适用于该批交接。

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
   - 完整证明放入同路径的 `Coelestis/` 模块，并在根 `.lean` 文件中挂载导入。全库严禁新增任何自定义 `axiom`。
3. **尊重署名并记录编号变更。** 如实填写 `by`、`contribution` 以及引用外部开源项目时的 `from`；新本地证明的作者按 [AGENTS.md](../../AGENTS.md) 限定为 `Claude Opus 5.5 medium` 或 `GPT-6.2 Sol medium`。核实实际写作者和推理档位，保留既有署名，不从认领或验证推断作者。数据库整理阶段允许通过[编号迁移记录](../numbering.md)调整理论和子命题编号、补用退役空位。正式冻结后编号永久保留；退役条目须保留墓碑记录（tombstone），子命题间的 `depends` 仅在实际证明确有依赖时填写。
4. **严格区分机器核验与人工科学审阅。** Lean 内核只担保「证明严格推出了写下的形式化命题」；至于这条命题是否忠实表达了物理理论，必须由研究者对照原始文献独立审阅，并单独记录于 `reviewed`。`status = "proved"`、本机编译通过或 AI 工作记录均不代表通过科学审阅。若有范围收窄或附加条件，须在条目中如实写明。

完整的准入细则与暂行入库说明见 [AGENTS.md](../../AGENTS.md)。引入第三方开源 Lean 代码至 `vendor/` 时，须完整保留原项目的许可证与版权声明，并在该库的 `PORTING.md` 中逐笔记录移植修改（详见[引入说明](../imports.md)与[来源规范](../provenance.md)）。

## 按改动运行核查

请使用 Python 3.11 及以上版本与项目固定的 Lean 工具链（配置步骤见[环境与检查](../setup.md)）。在仓库根目录运行与你改动相匹配的检查，并在提交时如实说明哪些已在本机通过、哪些仍待 CI 或 Linux 沙箱核验：

```bash
python3 scripts/check_catalog.py
python3 scripts/check_proposition_history.py --base HEAD
bash scripts/check.sh
python3 scripts/export_editions.py
```

请在具有完整 Git 历史的工作副本中刷新版本记录。文献变更也可能影响中英文 README、站点数据与合集。检查并一同提交相关生成文件，再次运行生成器确认无新增差异。普通推送到 main 会运行轻量 CI。全量 Lean 构建和沙箱 comparator 需单独触发。

| 改动范围 | 需运行的检查与注意事项 |
|---|---|
| 目录、双语讲解或文献记录 | 运行 `python3 scripts/check_catalog.py` 与 `python3 scripts/check_proposition_history.py --base HEAD`。运行 `bash scripts/check.sh` 会同步刷新生成的网站数据与部分文档，提交前请核查 `git diff`。 |
| Lean 命题、测试或证明 | 编译对应的 `CoelestisStatements/`、`CoelestisTest/` 与 `Coelestis/` 模块，并在装有 `bubblewrap` 的 Linux 环境中运行 `python3 scripts/comparator.py --run <ID>`。macOS 下的 `--no-sandbox` 便于本地开发自查，但不能替代最终的沙箱准入核验。`bash scripts/check.sh --lean` 会执行完整编译与比较器检查（运行前请先读[环境与检查](../setup.md)）。 |
| 星图前端（`site/`） | 运行 `python3 scripts/export_sky.py` 与 `python3 scripts/check_site_data.py`，并在本地浏览器打开对应页面，确认布局、键盘与触屏交互正常，且浏览器控制台无报错。 |

**日常维护守则：**
- 切勿手工编辑自动生成的文件（如 `site/*.json`、`site/*.gz`、`docs/generated/census.md`、`docs/generated/libraries.md`、`comparator/*.json`），请修改源数据后重跑生成脚本；
- 生成证明内部快照耗时较长，若多人/多任务并行推进，请先协调再刷新，避免覆盖他人的进行中产物；
- 切勿提交本地临时协作记录、密钥、`.lake/` 缓存或编译日志；
- 如需调整 55 个研究方向的分类体系（`ROADMAP.md`）或升级第三方库固定版本，请先与维护者沟通。

## 同行之道

请在审阅时保持具体与善意：只质询假设、模型与推导步骤，不对人下评断。尊重他人尚未完工的探索，尽早坦诚沟通不确定性与冲突；尚未核验的设想只要标清状态，同样是有价值的起点。在这座星图里，我们尤其欢迎那个在熟悉推导前驻足、在页边留下一句批注的人：**「这里似乎还少了一个条件。」**
