# Proposition index · 命题编目与审核

A theory groups related results. Each numbered proposition in the [catalogue](../../catalog/) identifies a specific statement. Match its parent ID and exact Lean declaration against the pinned source, then compare the definitions, hypotheses and conclusion. File order never determines an ID. See the [numbering policy](../numbering.md).

一项理论可以包含多个结果。[目录](../../catalog/)中的每个命题编号都指向具体陈述。核查时，用父条目编号和完整 Lean 声明名定位固定版本的源码，再逐项比较定义、假设和结论。编号不由文件顺序决定，详见[编号规则](../numbering.md)。

Only explicit proposition links establish catalogue prerequisites. A theory-level link does not specify which propositions depend on one another. Lean checks the formal statement. Independent scientific review asks whether that statement captures the intended result. See [proof provenance](../provenance.md).

命题间的前置关系须明确登记，不能由理论间的连线推断。Lean 检查证明是否成立，独立科学审核则判断形式陈述是否准确表达了原来的科学结果。详见[证明来源](../provenance.md)。

<a id="special-cases"></a>
## Special cases · 特例何时值得独立编目？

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

## Upstream source census · 第三方 Lean 源码普查

Run from the repository root. The JSON records declaration locations and unmatched catalogue references. The TSV prioritizes unindexed theorems and lemmas in files already linked to at least one numbered proposition. A shared source file suggests where to look. It does not assign a parent or establish scientific relevance.

从仓库根目录运行。JSON 记录声明位置与未匹配的目录引用。TSV 优先列出已关联至少一个编号命题的文件中尚未编目的定理和引理。同文件只提示检索方向，不指定父条目，也不证明科学相关性。

```sh
python3.11 scripts/vendor_declaration_census.py --out build/vendor-declarations.json --queue build/vendor-candidates.tsv --unlinked build/vendor-unlinked.tsv --base HEAD
```

`--unlinked` lists vendored Lean files outside all catalogue `from` sources, including files with no detected declarations. Module anchors count as file links. Directory sources and FormalChem registry paths are expanded even without numbered propositions. Counts exclude declarations marked private by the scanner. An import in Lean alone is not a catalogue link.

`--unlinked` 列出所有目录 `from` 来源以外的第三方 Lean 文件，包括未检测到声明的文件。模块锚点计作文件关联；目录来源和 FormalChem 注册路径即使没有子编号也会展开。计数排除扫描器识别为 private 的声明。仅有 Lean 导入不等于目录关联。
