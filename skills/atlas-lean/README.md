# atlas-lean · Agent Skill

**物质科学 Lean 形式化技能** · **An Agent Skill for formalizing the physical sciences in Lean**

[SKILL.md](SKILL.md) 给 AI 智能体提供工作流程，[检查脚本](scripts/)辅助核验。本页是写给研究者的双语手册。

[SKILL.md](SKILL.md) gives AI agents the workflow, and the [scripts](scripts/) automate selected checks. This bilingual guide is for researchers.

## 从 GitHub 安装 · Install from GitHub

用 Node.js 和 npx 安装到个人技能目录。下方命令同时安装到两个客户端，也可以在 `-a` 后只保留一个名称。
Use Node.js and npx to install for both clients, or keep just one client name after `-a`.

```sh
npx skills add sherrylixuecheng/atlas-coelestis --skill atlas-lean -g -a codex claude-code --copy
```

在本地 Atlas 仓库根目录启动客户端。Codex 用 `$atlas-lean`，Claude Code 用 `/atlas-lean`。安装技能不会安装 Lean 或下载项目依赖。
Open your local Atlas checkout and invoke `$atlas-lean` in Codex or `/atlas-lean` in Claude Code. Install Lean and the project dependencies separately for builds.

## 一道眉批 · A question in the margin

**一个下界，一定能取到吗？** 在开区间 (0, 1) 上，函数 f(x) = x 的下确界是 0。没有一个点能取到它。读到「最低能量」时，值得停下来问一句，眼前的证明走到了哪一步？

**Must a lower bound be attained?** On the open interval (0, 1), the infimum of f(x) = x is zero. No point attains it. When a paper speaks of a minimum energy, how far does its proof go?

## 试读一页 · Read a page

翻开 [Lean 陈述 · Statements](https://github.com/sherrylixuecheng/atlas-coelestis/blob/main/CoelestisStatements/QuantumFoundations/Variational.lean)。这里的系统由非零有限维复空间上的厄米矩阵描述。先找量词，再打开[证明 · Proofs](https://github.com/sherrylixuecheng/atlas-coelestis/blob/main/Coelestis/QuantumFoundations/Variational.lean)和[测试 · Tests](https://github.com/sherrylixuecheng/atlas-coelestis/blob/main/CoelestisTest/QuantumFoundations/Variational.lean)。

Open the [Lean statements](https://github.com/sherrylixuecheng/atlas-coelestis/blob/main/CoelestisStatements/QuantumFoundations/Variational.lean). The model uses a Hermitian matrix on a nonzero finite-dimensional complex space. Read the quantifiers before opening the [proofs](https://github.com/sherrylixuecheng/atlas-coelestis/blob/main/Coelestis/QuantumFoundations/Variational.lean) and [tests](https://github.com/sherrylixuecheng/atlas-coelestis/blob/main/CoelestisTest/QuantumFoundations/Variational.lean).

| 声明 · Declaration | 读法 · Reading |
|---|---|
| `rayleigh_ritz` | 对每个非零试探态，瑞利商不低于最小本征值。Every nonzero trial state has a Rayleigh quotient at least as large as the lowest eigenvalue. |
| `rayleigh_ritz_attained` | 存在一个归一化态恰好取到这个值。There exists a normalized state that attains the bound. |

试着划出两条声明中的有限维假设。换成无限维空间时，哪些步骤需要重新论证？
Locate the finite-dimensional assumption in both declarations. Which steps would need a new argument in infinite dimensions?

## 证明拆到哪一步？ · How far should a proof be split?

「能量有多低？」和「是否存在达到这个下界的态？」值得分成两条命题，读者却可以在同一页读完它们。推导中一次代数变形留在原证明里就好。若一段估计让主线难以辨认，可以在同一文件里写成私有引理。等到其他文件确实需要复用它，或确认编译瓶颈无法在文件内解决时，再考虑独立模块。

“How low can the energy go?” and “Does any state attain that bound?” deserve separate statements
on the same page. Keep a routine algebraic step inline. If an estimate obscures the main argument,
give it a private lemma in the same file. Consider a separate module when another file needs the
result or a measured compilation bottleneck persists after local simplification.

## 在本地试用 · Try it locally

在仓库根目录运行以下命令。需要 Python 3.11。静态检查读取陈述、证明和测试，不启动 Lean。
From the repository root, use Python 3.11 to inspect the three files without starting Lean.

```sh
S=skills/atlas-lean/scripts
python3.11 -B "$S/verify_module.py" --static QuantumFoundations/Variational
```

应能看到上面两条声明和未编译提示。静态检查只能发现部分文本差异与禁用写法。
Expect both names and an “Unbuilt by this check” notice. This screen detects some signature differences and prohibited constructs.

`REVIEW` 提示需要人工复核的辅助引理可见性、公开定理或陈述侧引理的编号，以及已编号声明缺少镜像的情况。提示不影响退出状态，不写入源码或目录。
The advisory `REVIEW` notices flag helper visibility, missing active proposition IDs for public
theorems or mirrored lemmas, and numbered declarations missing a statement mirror. They leave the
exit status and repository files unchanged.

只含定义的模块在陈述与证明一致且有测试时通过；汇总类模块（文件名含 Assembly、ScopeClosed、Parent）可不单独写测试。
Definitions-only modules pass when statement and proof match and a test exists; assembly-type modules (Assembly, ScopeClosed, Parent) need no test file of their own.

## 共建 · Work with an agent

支持仓库技能的客户端可读取 [SKILL.md](SKILL.md)。也可以把下列任务连同文件路径交给助手，或自己逐项核对。
An agent can read [SKILL.md](SKILL.md) directly. Try this read-only task with an assistant or work through it yourself.

> 请使用 `$atlas-lean` 对照 `QuantumFoundations/Variational` 中的两条声明，逐一列出假设、量词和结论，指出哪一步需要存在性证明。只读，不编译，不改目录。
> Use `$atlas-lean` to compare the two statements in `QuantumFoundations/Variational`. Identify the assumptions, quantifiers and conclusions. Which step requires an existence proof? Read only, without compiling or editing the catalogue.

- [科学范围 · Scientific scope](reference/scientific-scope.md) — 核查模型与假设。Check what the model assumes.
- [模块模板 · Module template](reference/module-template.md) — 分开写陈述、证明与测试。Write the statement, proof and tests separately.
- [入库清单 · Registration](reference/registration.md) — 核对来源、署名与覆盖范围。Check provenance, attribution and scope.

构建辅助脚本还需要 zsh 和[项目工具链](https://github.com/sherrylixuecheng/atlas-coelestis/blob/main/docs/setup.md)。本地协调文件 `docs/proof-queue.local.md` 不随仓库分发。若没有共享队列，请先与维护者确认分工。入库遵循[仓库规则](https://github.com/sherrylixuecheng/atlas-coelestis/blob/main/AGENTS.md)。
Build helpers also require zsh and the [project toolchain](https://github.com/sherrylixuecheng/atlas-coelestis/blob/main/docs/setup.md). The local coordination file `docs/proof-queue.local.md` is not distributed. Coordinate with maintainers before claiming work. Follow the [repository rules](https://github.com/sherrylixuecheng/atlas-coelestis/blob/main/AGENTS.md) for admission.

Lean 检查给定陈述的证明。比较器核对登记的陈述与证明，科学审阅仍需判断这个陈述是否忠实于原问题。
Lean checks the proof of a stated claim. The comparator checks it against the registered statement. Scientific reviewers still have to judge whether that statement captures the intended science.
