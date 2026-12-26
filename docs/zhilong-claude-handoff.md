# Atlas 交接给志龙和 Claude

2026-12-26 · 第二批 · 公开基线 [f567718b](https://github.com/sherrylixuecheng/atlas-coelestis/commit/f567718b31c9aa207cf9378ed5e93d488c823cab)

## 上一批

[205 条回传](zhilong-handoff-205/README.md)已合入 main，原分支已关闭。187 套中采用交接稿 174 套，另 13 套沿用本地版本。源码接入不代表 Lean 或沙盒验证通过。构建、验收和父条目组装由本地负责，请勿重交。

## 这一批 · 只做剩余缺口

[248 条任务表](zhilong-labelled-versions.md)包括 246 条 `labelled-version` 和 2 条 `key-step-assumed`（CD-33、FL-29）。请从末列的具体问题开始，保留已有版本。54 条标有“本地待验”，只做与现有目标分离的增量。另有 64 条标有“先定范围”，两类可以重合。若文献只支持现有版本，注明证据即可，不必强行推广。

1. **证明**：补上完整定理，或补上通向它的一个明确步骤，比如去掉一个假设、推广一个维度或一个情形。
2. **反例**：说明更窄的范围确有必要。写清删掉的条件、保留的前提和失败的结论。
3. **记录**：两者都做不到时，写明尝试过的范围，以及还缺的那一步推导。

每批最多五条，做完一批回传一批。CP-04、CP-102 和 AC-40 本轮只做文字核对，相关证明由本地推进。

## 首批五条

| ID | 从哪一步开始 |
|---|---|
| [QM-16](zhilong-labelled-versions.md#task-qm-16) | 定义 9j 符号，证明它乘四个 √(2j+1) 因子后等于两种四角动量耦合态的重叠，再给出用 6j 的求和展开 |
| [CG-01](zhilong-labelled-versions.md#task-cg-01) | 证明 e − v + c 等于圈空间维数，也就是使图变成森林所需删去的最少边数 |
| [TH-48](zhilong-labelled-versions.md#task-th-48) | 本地已写单反应隐函数分支及响应公式。只做多反应推广，先处理反应坐标 Hessian 可逆时的局部向量分支 |
| [PT-11](zhilong-labelled-versions.md#task-pt-11) | 由能量的一阶变分推出 Euler–Lagrange 方程，不再把它当作定义；再证明 tanh 剖面在连接 ±1 的剖面中能量最小 |
| [MD-11](zhilong-labelled-versions.md#task-md-11) | 把 Zwanzig 恒等式从有限状态推广到连续构型空间，即一般测度下的 Boltzmann 权重 |

## 每条怎么做

### 0 · 开工前

- 读 [AGENTS.md](../AGENTS.md)、[Atlas 证明流程](../skills/atlas-lean/SKILL.md) 和[维护流程](../skills/atlas-lean-maintenance/SKILL.md)。
- 从最新 `main` 开一个新分支 `handoff/zhilong-labelled-248`，运行 `git rev-parse HEAD` 记下基线。
- 每批开始前同步最新 main，按 ID、模块名和定理结论查[任务表](zhilong-labelled-versions.md)、[上一批回传](zhilong-handoff-205/table.md)、当前目录和公开源码。也查其他 ID 下的同义结果。有重复就引用本地版本，注明剩余差别。无需访问维护者的私有队列。

### 1 · 写出完整命题

- 依次读目录条目的 `name`、`note`、`propositions`、`module` 和 `lean`，再读对应的 Lean 文件，弄清现在证了什么。
- 先确定文献支持的命题与适用范围。查找原始定理，可以是原论文、经典教材或核对过的二手来源，记下定理号、公式号或页码。不要凭记忆引用：文献信息从 Crossref、arXiv 或 OpenAlex 取，带 DOI、arXiv 号或 ISBN。
- 用文字写出完整定理的设定、每条假设和结论，再逐条列出它和现有 Lean 陈述的差别，例如维数、有限与连续、特例与一般、作为输入的假设。`note` 没写欠缺范围的 64 条，这一步的结果本身就要回传。

### 2 · 查已有形式化

- 搜本仓库的其他方向、`CoelestisShared/`、`vendor/`、Mathlib，以及线上 Lean 项目（physlib、lean_dft 等）。
- 找到可用的声明，记下仓库、提交、许可证、声明名、假设和证明状态，直接调用，不重写。

### 3 · 选一个差别动手

- 每次只处理第 1 步列出的一个差别，从最小、最接近现有证明的那个开始。
- 能证就证；证明只在特定模型下成立时，另写一个具体推论，原定理保留。
- 怀疑差别不可去掉时，先在小维度、边界值、退化情形或最简单的几何里找反例，并验证其余前提都成立、结论确实失败。不要为凑数制造反例。

### 4 · 写 Lean 草稿

- 新建模块，不改现有模块和已审陈述。三件套同名同路径：`Coelestis/<Dir>/<File>.lean` 放证明，`CoelestisStatements/<Dir>/<File>.lean` 放同名陈述（证明写 `sorry`），`CoelestisTest/<Dir>/<File>.lean` 放测试。
- 测试至少要有一个见证，说明假设能同时成立，再加一个已知答案检查。不要写 `example : True` 这类空测试。
- 物理假设写成有名字的显式假设，如 `hHerm`、`hPos`，不要藏进定义；不要弱化现有陈述，不要加同义假设。
- 证明和测试里不得出现 `sorry`、`admit`、`axiom`、`native_decide`、`implemented_by`。导入用 Mathlib 细分模块，不要整包 `import Mathlib`。
- 新结果不自己编号，在回传里写“拟编为某条目下、排在某前置结果之后”；辅助引理不编号。
- 证明作者只能是 Claude Opus 5.5 medium 或 GPT-6.2 Sol medium。在文件头和回传里如实记录实际模型和推理强度。其他模型仅做查证与文字记录。

### 5 · 本阶段的边界

- 暂停构建：不运行 Lean、Lake、comparator、GZ 或手动触发 CI，草稿由本地排队构建。
- 不改目录的 `status`、`fidelity`、`reviewed`、`by` 和编号，改动建议写进回传。
- 不碰论文、缓存、回执和生成文件，不覆盖其他会话的修改。

## 回传格式

把以下内容推到分支 `handoff/zhilong-labelled-248`：Lean 草稿按仓库路径放置，文字材料放在 `docs/zhilong-handoff-248/`。每个 ID 在 `docs/zhilong-handoff-248/table.md` 写一行，列如下：

| 列 | 内容 |
|---|---|
| ID | 目录编号 |
| 完整命题 | 第 1 步写出的定理，附文献与定理号或页码 |
| 现有范围 | 现有 Lean 声明名及其实际证明的内容 |
| 本次结果 | 证明、反例或记录三选一，一句话说明 |
| 保留假设 | 本次结果仍然依赖的前提 |
| 剩余缺口 | 离完整定理还差什么 |
| 查重 | 第 2 步找到的已有形式化，没有就写“未找到”及搜索范围 |
| 草稿文件 | 三件套路径 |
| 待验证目标 | 陈述文件中的全部定理名 |
| 拟编号与 fidelity | 例如“QM-16 下，排在 QM-16.4 之后；完整后建议 faithful” |
| 写作模型 | 模型和推理强度 |

证明全文按批放在 `docs/zhilong-handoff-248/proofs/<批次>.md`。区分“已证”“已写未构建”“只有纸面证明”“只有数值支持”和“未解决”。发现原条目疑似有错时，附最小见证单独列出。
