# Module template (three files, same relative path)

[中文](#zh) · [English](#en)

<a id="en"></a>

## `Coelestis/<Dir>/<File>.lean` (proof)
```lean
import Mathlib.Analysis.SpecialFunctions.Pow.Real   -- or the drafts this builds on
import Coelestis.<Dir>.<Draft>

/-!
# <Theory in words> (<catalogue id>)

Setting and assumptions: <every physical assumption, each an explicit hypothesis below>.
Version: <which version of the named theorem; others are separate entries>.
Proof sketch: <two or three lines>.
Not covered: <what the name might suggest but this file does not prove>.
Catalogue id: <XX-NN>. Written by <model label>.
-/

set_option autoImplicit false

namespace Coelestis.<Dir>

theorem headline_name (x : ℝ) (hPos : 0 < x) : ... := by
  ...

end Coelestis.<Dir>
```

## `CoelestisStatements/<Dir>/<File>.lean`
The same imports (statement-side drafts: `CoelestisStatements.<Dir>.<Draft>`), the same docstring, the
same `def`s with bodies copied verbatim, and every theorem with the identical header and proof `sorry`.
Keep namespace, section variables, instance arguments and binder order identical. Omit private
proof helpers. Never import a proof into Statements, even indirectly through a common helper.
Check both import closures. Header screening alone cannot establish this separation.
In the proof file, put proof-only defs after the last shared definition. Helpers used by shared
definitions or theorem statements are public and identical in both files. A definition that embeds
a proof goes in `CoelestisShared/`. See *Writing for the comparator* in `SKILL.md`.

## `CoelestisTest/<Dir>/<File>.lean`
At least one **non-vacuity witness** (an `example` or theorem showing all hypotheses of the headline can
hold together, e.g. a concrete small system) and one **known-answer check** of a definition
(e.g. a value at a special point). Import the proof module and exercise its actual definitions.
Avoid restating the theorem as its own test. No `sorry`.
Assembly, scope-closed and parent modules (file names containing `Assembly`, `ScopeClosed` or `Parent`)
need no test file of their own, and a definitions-only module passes when statement and proof match and a
test exists. Never add a placebo test such as `example : True` or `(0 : ℝ) = 0`.

---

<a id="zh"></a>

## 一个模块，三份文件

三份文件使用相同的相对路径。上方的 [Lean 示例](#en) 是三者共用的书写模板。

### 证明

在 `Coelestis/<Dir>/<File>.lean` 中导入所需的 Mathlib 模块和已有草稿。文件开头写明理论名称、目录编号、物理背景、假设、具体版本、两三行证明思路、未覆盖的情形以及实际作者。把每项物理假设明确列为命题前提。不同版本分别登记。关闭 `autoImplicit`，在 `Coelestis.<Dir>` 命名空间内陈述并证明定理。

### 陈述

`CoelestisStatements/<Dir>/<File>.lean` 使用对应导入，草稿改从 `CoelestisStatements.<Dir>.<Draft>` 引入。照录模块说明、定义及其函数体、定理头，证明写作 `sorry`。命名空间、节变量、实例参数和绑定顺序都需一致。略去证明专用的私有引理。检查两边完整的导入链，防止陈述直接或经共享模块间接导入证明。只对照声明头无法确认这一点。证明文件中仅供证明使用的定义放在最后一个共享定义之后；共享定义或定理陈述用到的辅助定义须为公开，且两边完全一致；内嵌证明的定义放入 `CoelestisShared/`。详见 `SKILL.md` 的 *Writing for the comparator*。

### 测试

`CoelestisTest/<Dir>/<File>.lean` 导入证明模块，直接使用其中的定义。至少提供一个能同时满足主命题全部假设的具体例子或定理，再用一个独立的已知答案检验定义，例如计算特殊点的值。避免把待测定理重述成测试。测试中不得使用 `sorry`。汇总类模块（文件名含 `Assembly`、`ScopeClosed` 或 `Parent`）不必单独写测试，只含定义的模块在陈述与证明一致且有测试时通过。不得添加 `example : True` 或 `(0 : ℝ) = 0` 这类空洞测试。
