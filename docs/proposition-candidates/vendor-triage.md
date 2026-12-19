# When does a special case deserve its own entry?

何时值得为特例独立编目？

Ask first: **which question can a reader answer with this special case that the general result does not answer directly?** Write the question down before considering an ID. A single fixed parameter value can refute a universal claim; conversely, dozens of parameter instances may only be checking the same formula.

先问：**这个特例能让读者回答哪个一般结果不能直接回答的问题？** 考虑编号之前先写下问题。一个固定参数值可以反驳全称主张；几十个参数实例也可能只是在检查同一公式。

## Calibrating the judgement with three groups of declarations

用三组声明校准判断

- **One salt, three treatments.** In the [original declaration](../../vendor/FormalChem/ChemPaperLib/AnalyticalChemistry/SolubilityProductPrecipitation.lean#L152), strict decrease for a 1∶1 salt takes a=b=1 directly in the general theorem, and can serve as an example under AN-02.2. Strict convexity explains how the curve relates to its chords; the general version deserves review first, with the 1∶1 version attached below it. Solubility tending to zero as concentration tends to infinity is a separate question: strict decrease alone does not guarantee a zero limit. A display should state that this is a mathematical extrapolation of the ideal dilute-solution formula.
- **The boundary of a model.** Under specific conditions, the derivative of the [full buffer capacity](../../vendor/FormalChem/ChemPaperLib/AnalyticalChemistry/AcidBase.lean#L132) is nonzero at h=Ka. This explains why the acid-pair peak position of AN-01.4 cannot be carried over to a model with water terms. It neither refutes the original proposition nor finds a new peak position.
- **One model, with the reference system and the numerical benchmark kept apart.** For the [Hubbard dimer](../../vendor/lean_dft/DFT/Lattice/Bridge/HubbardDimerAsymmetric.lean) at U=0, the existing DF-03.2 gives, for t>0 and |x|<1, the non-interacting kinetic-energy functional and a potential realizing the given density, and can be used on its own as a Kohn–Sham reference. The interval proof at fixed t=1, U=4, x=1/4 stays next to DF-05.4 for numerical checking. Both are Lean proofs.

三组校准例子：

- **一种盐的三种处理。** [原始声明](../../vendor/FormalChem/ChemPaperLib/AnalyticalChemistry/SolubilityProductPrecipitation.lean#L152)中，1∶1 盐的严格递减性直接由一般定理取 a=b=1 得到，可作为 AN-02.2 的例子。严格凸性说明曲线与弦的关系，应先审核一般版本，再附 1∶1 特例。浓度趋于无穷时溶解度趋零是独立问题，严格递减本身不保证零极限；展示时应注明这是理想稀溶液公式的数学外推。
- **模型边界。** 特定条件下，[完整缓冲容量](../../vendor/FormalChem/ChemPaperLib/AnalyticalChemistry/AcidBase.lean#L132)在 h=Ka 处导数非零，说明 AN-01.4 的酸对峰位置不能直接用于含水项的模型；它既不反驳原命题，也没有求出新峰位。
- **区分参考体系与数值基准。** U=0 的 [Hubbard 二聚体](../../vendor/lean_dft/DFT/Lattice/Bridge/HubbardDimerAsymmetric.lean)已有 DF-03.2：在 t>0、|x|<1 下给出无相互作用动能泛函及实现指定密度的势，可独立作为 Kohn–Sham 参考。固定 t=1、U=4、x=1/4 的区间证明保留在 DF-05.4 旁作数值核查；两者都是 Lean 证明。

## Triage and re-checking

初筛与复核

The local triage table `vendor-triage.tsv` (not published) locates each item by source path and full declaration name. First read the definition, hypotheses, conclusion and neighbouring IDs; record the scientific role, the comparison target and the reason; then choose one action. The action values in the table are the literal labels used in the TSV.

本地初筛表 `vendor-triage.tsv`（不公开）用源码路径和完整声明名定位条目。先阅读定义、假设、结论和相邻编号，记录科学角色、对照目标与理由，再选择动作。表中的动作值是 TSV 实际使用的字面标签。

| Action | Judgement and next step |
|---|---|
| `送审` (submit for review) | There is an independent question, such as a new property, a counterexample revealing a failure condition, or a solvable model with independent use. State what it gives beyond existing propositions, then follow the [catalogue review process](README.md). |
| `附例` (attached example) | Only a parameter substitution, boundary value or equivalent corollary. Record the substitution conditions, result and source under the bilingual explanation of the parent proposition. If the parent proposition has no ID yet, give its declaration name in the reason first. |
| `基准` (benchmark) | A known answer for fixed inputs. Keep the parameters, units or normalization convention, and the exact value or interval for tests. If it can rule out some universal claim, reconsider submitting it for review. |
| `支撑` (support) | A proof step, rewrite, alias or wrapper. Keep the source pointer. Private declarations are not used as publicly citable Lean names. |
| `待核` (to be checked) | Missing comparison, unclear attribution or ambiguous mathematical interpretation. Record the doubts and assign no ID for now. Unread rows default to this class. |

动作说明：`送审` 表示有独立问题，如新性质、揭示失效条件的反例或有独立用途的可解模型；说明相对既有命题增加什么，再走[编目审核流程](README.md)。`附例` 仅为参数代入、边界值或等价推论，在父命题双语说明下记录条件、结果和来源；父命题尚无编号时先在理由中写明声明名。`基准` 是固定输入的已知答案，保留参数、单位或归一化约定及精确值或区间用于测试；若可排除全称主张，应重新考虑送审。`支撑` 为证明步骤、改写、别名或包装，保留源码指针；私有声明不作为公开引用的 Lean 名。`待核` 用于缺少对照、署名不清或数学含义有歧义的条目，记录疑问且暂不编号，未读行默认归此类。

Being in the same file is only a search hint. The `compare_with` column in the table is for side-by-side reading; it is not written into `depends` and does not mean the item is already linked on the site. The `role` here is a triage term, separate from the formal pre-review fields. Before admission, reread the current source and literature, and re-check existing IDs and upstream attribution. Declaration verification and human scientific review are recorded separately. If an upstream declaration with the same name changes, the judgement must be made again.

同文件仅是检索线索。`compare_with` 用于对读，不写入 `depends`，也不表示网站已有连线。这里的 `role` 是初筛术语，与正式预审字段不同。准入前重读当前源码与文献，复核既有编号和上游署名。声明核验与人工科学审核分开记录；上游同名声明改变后必须重新判断。

## Reproduction worksheet

可复现工作表

First generate the candidate table following the [source census](README.md#upstream-source-census--第三方-lean-源码普查), then run the following command from the repository root. The output is for triage only; durable records go in the triage table. Records that have left the candidate queue stay in the triage table and are checked separately for whether they have been catalogued or moved.

先按[源码普查](README.md#upstream-source-census--第三方-lean-源码普查)生成候选表，再从仓库根目录运行下列命令。输出仅供初筛，长期记录写入初筛表。离开候选队列的记录仍保留在初筛表中，单独核对是否已编目或迁移。

```sh
python3.11 - <<'PY'
import csv
from collections import Counter

def read(path):
    with open(path, encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))

def key(row):
    return row["file"], row["name"]

notes = read("docs/proposition-candidates/vendor-triage.tsv")
index = {key(r): r for r in notes}
assert len(index) == len(notes), "duplicate triage records"
with open("build/vendor-candidates.tsv", encoding="utf-8", newline="") as source:
    reader = csv.DictReader(source, delimiter="\t")
    rows = list(reader)
counts = Counter(map(key, rows))
with open("build/vendor-triage.tsv", "w", encoding="utf-8", newline="") as f:
    writer = csv.DictWriter(f, [*reader.fieldnames, "action", "role", "compare_with", "reason"], delimiter="\t")
    writer.writeheader()
    for row in rows:
        row["action"] = "待核"
        if counts[key(row)] == 1:
            row.update(index.get(key(row), {}))
        writer.writerow(row)
print(Counter(r["action"] for r in rows))
print("old records to re-check", [k for k in index if counts[k] != 1])
PY
```
