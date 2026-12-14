# 特例何时值得单列？

先问一句，**读者查到这个特例，能回答哪个一般结论没有直接回答的问题？** 把问题写清楚，再考虑编号。一个固定参数值就能推翻全称断言；反过来，几十个参数实例也可能只是在核对同一公式。

## 用三组声明校准判断

- **同一种盐，三种处理。** [原始声明](../../vendor/FormalChem/ChemPaperLib/AnalyticalChemistry/SolubilityProductPrecipitation.lean#L152)中，1∶1 盐的严格递减直接取一般定理中的 a=b=1，可作为 AN-02.2 的例子。严格凸性解释曲线与弦的关系，值得先审一般版本，再把 1∶1 版本附在下面。浓度趋于无穷时溶解度趋零又是一个独立问题，严格递减本身不能保证极限为零。展示时应标明这是理想稀溶液公式的数学外推。
- **模型的边界。** [完整缓冲容量](../../vendor/FormalChem/ChemPaperLib/AnalyticalChemistry/AcidBase.lean#L132)在特定条件下于 h=Ka 处导数非零。这解释了为何 AN-01.4 的酸对峰位不能照搬到含水项的模型。它没有否定原命题，也没有求出新的峰位。
- **同一模型，参考体系和数值基准分开。** [Hubbard 二聚体](../../vendor/lean_dft/DFT/Lattice/Bridge/HubbardDimerAsymmetric.lean)取 U=0 后，已有的 DF-03.2 对 t>0、|x|<1 给出非相互作用动能泛函和实现指定密度的势，能独立用作 Kohn–Sham 参考。固定 t=1、U=4、x=1/4 的区间证明则保留在 DF-05.4 旁供数值核对。两者都是 Lean 证明。

## 分流与复核

[初筛表](vendor-triage.tsv)以源码路径和完整声明名定位。先读定义、假设、结论及相邻编号，记录科学角色、对照对象和理由，再选一个去向。

| 去向 | 判断和下一步 |
|---|---|
| 送审 | 有独立问题，如新性质、揭示失效条件的反例或有独立用途的可解模型。写明相较已有命题多得到了什么，再走[编目审核流程](README.md)。 |
| 附例 | 仅作参数代入、边界值或同义推论。拟在原命题的双语解释下写明代入条件、结果和源码。上位命题尚未编号时，先在理由中写出其声明名。 |
| 基准 | 固定输入的已知答案。保留参数、单位或归一化约定、精确值或区间供测试。若能排除某个普遍断言，重新考虑送审。 |
| 支撑 | 证明步骤、改写、别名或封装。保留源码线索。私有声明不作为公开可引用的 Lean 名。 |
| 待核 | 缺少对照、归属不明或数学解释有歧义。记录疑点，暂不分配编号。未读行默认归此类。 |

同文件只提供检索线索。表中 compare_with 用于对读，不写入 depends，也不表示已经挂到网站。这里的 role 是初筛用语，与正式预审字段分开。入库前重读当前源码和文献，复查现有编号及上游归属。声明核验与人工科学审核分别记录。若上游同名声明改变，须重新判断。

## 复现工作表

先按[源码普查](README.md#upstream-source-census--第三方-lean-源码普查)生成候选表，再在仓库根目录执行以下命令。输出仅供筛选，长期记录写在初筛表。已离开候选队列的记录保留在初筛表中，另行核对是否已编目或移动。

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
assert len(index) == len(notes), "重复初筛记录"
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
print("需重查的旧记录", [k for k in index if counts[k] != 1])
PY
```
