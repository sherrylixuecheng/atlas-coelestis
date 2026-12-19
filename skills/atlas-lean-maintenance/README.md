# atlas-lean-maintenance · 证明库维护技能

**Read-only audits of existing Atlas Lean proofs · 对已有 Atlas Lean 证明开展只读审查**

[SKILL.md](SKILL.md) provides the agent workflow; this guide explains how researchers can use it. Use [atlas-lean](../atlas-lean/README.md) for writing, building or admitting proofs.

[SKILL.md](SKILL.md) 提供智能体工作流程，本页面向研究者。编写、构建或选录证明请使用 [atlas-lean](../atlas-lean/README.md)。

## Install and invoke · 安装与调用

From the root of your local Atlas checkout, use Node.js and npx to install for both clients. Keep only `codex` or `claude-code` after `-a` if you use one client.

在本地 Atlas 仓库根目录，用 Node.js 和 npx 安装到两个客户端。只使用一个客户端时，在 `-a` 后保留 `codex` 或 `claude-code` 即可。

```sh
npx skills add ./skills/atlas-lean-maintenance -g -a codex claude-code --copy
```

Start your client at the checkout root. Invoke `$atlas-lean-maintenance` in Codex or `/atlas-lean-maintenance` in Claude Code. Installation adds only the skill; it does not install Lean or project dependencies. Reading needs no Lean build. For proof checks, follow [toolchain setup](../../docs/setup.md).

在仓库根目录启动客户端。Codex 使用 `$atlas-lean-maintenance`，Claude Code 使用 `/atlas-lean-maintenance`。命令只安装技能，不安装 Lean 或项目依赖。阅读练习无需构建 Lean；证明检查请遵循[工具链配置](../../docs/setup.md)。

## Start with a question · 从问题开始

> Use `$atlas-lean-maintenance` to trace the theories citing QM-06.1 and check how each uses the nondegeneracy assumption. Report the revision, exact declarations, assumptions and missing evidence. Read only; do not compile, regenerate snapshots or edit the catalogue.
>
> 使用 `$atlas-lean-maintenance` 追踪引用 QM-06.1 的理论，核查各自如何使用非简并假设。报告版本、精确声明、假设和缺失证据。只读，不编译、不重新生成快照、不修改目录。

The audit checks scientific fidelity, reuse, connections between theories, change impact and questions for expert review. Follow declarations through definitions, tests, pinned sources and the cited passage. Distinguish direct compiled references, explicit proposition prerequisites, theory relations and bibliography. Compilation alone does not establish that the formal statement captures the science.

审查涵盖科学忠实性、复用、理论联系、变更影响及专家复核问题。沿声明核查定义、测试、固定来源和引用原文，区分直接编译引用、明确命题前提、理论关系与书目。编译通过本身不能证明形式化陈述忠实于科学问题。

## Evidence helpers · 证据辅助脚本

Run from the repository root with Python 3.11. If the checkout lacks the skill, use the installed script’s absolute path.

在仓库根目录使用 Python 3.11。若仓库内没有技能文件，使用已安装脚本的绝对路径。

```sh
python3.11 -B skills/atlas-lean-maintenance/scripts/audit.py --rev HEAD
python3.11 -B skills/atlas-lean-maintenance/scripts/audit.py --worktree
```

The first reads a committed revision; the second observes live files, including new catalogue files. Report them separately. Use an exact revision for a release audit and `--top N` to adjust the shortlist. Exit code 2 for a snapshot mismatch means the graph cannot support current counts. Inspect changed declarations and snapshot provenance; do not regenerate a snapshot during a read-only audit. Matching names cannot detect a changed proof body.

前者读取已提交版本，后者观察当前文件（含新增目录文件），须分别报告。发布版审查应指定精确版本，`--top N` 可调整候选数量。快照不匹配时退出码为 2，表示图谱不能支持当前计数。应检查声明变化和快照来源，不在只读审查中重建快照。名称匹配无法发现同名证明体的变化。

## Trace scientific premises · 追踪科学前提

Before proposing consolidation or helper removal, check whether a declaration supplies an input to a conditional result, even if it has no callers. Record the target ID, exact hypothesis, source declaration, parameter mapping, remaining conditions and an example or counterexample. A special-case witness does not discharge arbitrary parameters. Do not use a downstream conclusion as its own premise.

提出合并或删除辅助引理前，须检查声明是否提供某条件结论的输入，即使尚无调用者。记录目标编号、精确假设、来源声明、参数映射、剩余条件和例子或反例。特例见证不能解除任意参数的义务，不能将下游结论反过来当作自身前提。

For an audit with an existing 302-format checklist and candidate CSV, replace the two placeholders with your local paths:

已有 302 格式检查表和候选 CSV 时，将下列两个占位符替换为本地路径：

```sh
python3.11 -B skills/atlas-lean-maintenance/scripts/premises.py CHECKLIST CANDIDATES
```

The local report groups related obligations while preserving every target. Separate incompatible assumptions, restricted models, trivial witnesses, empty windows and missing constructions. Editorial premise notes are distinct from compiled dependencies, machine verification and human approval.

本地报告分组相关义务，同时保留每个目标。应区分假设不相容、受限模型、平凡见证、空窗口和缺少构造。编辑前提注解与编译依赖、机器核验和人工认可分别记录。

## Scope and results · 范围与结果

The default audit changes no source, catalogue, claims, ratings, receipts, generated files or author credits, and never sets `reviewed`. Keep pending drafts separate from published evidence. Reports stay in chat unless a file is requested; working notes belong in ignored `build/`.

默认审查不修改源码、目录、主张、评级、回执、生成文件或作者署名，也不设置 `reviewed`。待核验草稿与已发布证据分开。未要求文件时在对话中报告；工作笔记放入忽略的 `build/`。

Each finding should identify the revision, ID, source location, actual claim, evidence or gap, impact, confidence and next check, with the examined population and sample. P0 means a demonstrated scientific misstatement or invalid evidence; P1 covers unresolved scope, reuse or dependency questions; P2 covers maintainability. Stale graph data is a data issue. Ask experts precise questions and distinguish human review, AI pre-review, compilation, comparator receipts and imported provenance.

每项发现应列明版本、编号、来源位置、实际主张、证据或缺口、影响、置信度和下一步检查，并说明总体与抽样范围。P0 指已证实的科学误述或无效证据，P1 指未解决的范围、复用或依赖问题，P2 指可维护性改善。过期图谱属于数据问题。向专家提出可明确判断的问题，并区分人工审核、AI 预审、编译、比较器回执和导入来源。

Repairs require authorization and the [atlas-lean workflow](../atlas-lean/SKILL.md), preserving IDs and statement contracts and following the [repository rules](../../AGENTS.md). An audit implies no commit, publication or toolchain migration.

修复需得到授权并遵循 [atlas-lean 流程](../atlas-lean/SKILL.md)，保留编号与陈述契约，遵守[仓库规则](../../AGENTS.md)。审查不隐含提交、发布或工具链迁移授权。
