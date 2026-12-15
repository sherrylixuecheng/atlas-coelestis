"""Package local read-only survey results. Keep raw GitHub data out of git."""
from collections import Counter
import csv
import json
from pathlib import Path
from zipfile import ZipFile, ZIP_DEFLATED
from sweep import OUT
from screen import report


def table(name):
    with (OUT/(name+".csv")).open() as f:
        return list(csv.DictReader(f))


def package():
    report()
    main = table("screen")
    fields = [(title, table(k)) for title,k in
              [("化学","chemistry"),("物理","physics"),("材料科学","materials"),("其中，量子计算","quantum-computing")]]
    code = table("source-coverage")
    caps = [r["term"] for r in code if int(r["largest result count"])>1000]
    coverage = [json.loads(p.read_text()) for p in [OUT/"lean-coverage.json",OUT/"supplement/readmes-coverage.json"]]
    repos = json.loads((OUT/"lean.json").read_text())
    supplement = json.loads((OUT/"supplement/readmes.json").read_text())
    with (OUT/"repository-index.csv").open("w", newline="") as f:
        writer = csv.writer(f,lineterminator="\n")
        writer.writerow(["repository","fork","archived","url"])
        for item in sorted(repos,key=lambda x:x["nameWithOwner"].lower()):
            n = item["nameWithOwner"]
            writer.writerow([n,item["isFork"],item["isArchived"],"https://github.com/"+n])
    lines = ["# GitHub 物质科学 Lean 普查", "",
             "公开仓库创建时间截止于 "+max(r["query"].split("..")[-1] for r in coverage[0])+"。检索时的索引和发行状态可能继续变化。", "",
             f"语言索引返回 {len(repos):,} 个独立公开仓库，其中 {sum(r['isFork'] for r in repos):,} 个标为分叉。学科表排除分叉及无法确认来源的项目。按分片统计，GitHub 报告 {sum(r['reported'] for r in coverage[0]):,} 条。README 补查返回 {len(supplement):,} 个独立仓库，与语言索引重叠。另检索 {len(code)} 个 Lean 源文件关键词。", "",
             f"学科初筛共 {len(main):,} 个独立仓库。按仓库名、描述、根目录和公开索引自动筛选。表中数字是检索线索，不能用来统计已形式化的理论或判断项目质量。领域可交叉，量子计算计入物理。", "",
             "| 方向 | 初筛 | 有发行版 Lean 路径 | Atlas 目录有直接引用 |","|---|---:|---:|---:|"]
    for label,rows in fields:
        lines.append(f"| {label} | {len(rows)} | {sum(bool(int(r['release Lean files'] or 0)) for r in rows)} | {sum(r['atlas']=='mapped' for r in rows)} |")
    lines.extend(["",f"在学科表中，{len(table('releases'))} 个仓库的发行树发现 Lean 路径，{sum(r['atlas']=='unlisted' for r in table('releases'))} 个没有匹配本地记录。文件计数略去 lakefile.lean 和常见依赖目录，可能包含测试或第三方文件。默认分支提交与发行标签分列，禁止混作同一版本。","",
      "## 阅读顺序","","1. 先看 releases.csv 和 quantum-computing.csv。shortlist.csv 是多种信号重合的未登记或旧筛选排除项。revisit.csv 汇集需重看的量子计算项目。","2. screen.csv 按仓库去重。chemistry.csv、physics.csv、materials.csv 可交叉。context.csv 另存归档、词义不清或发行树缺 Lean 的结果。repository-index.csv 是原始语言索引，包含非物质科学仓库。","3. atlas 列中 mapped 表示 Atlas 已有目录引用，reference、require、blocked 等沿用库计划。mentioned only 表示普查文字提到名称。prior-exclude 和 prior-review 是旧筛选标记，unlisted 表示未按名称匹配，仍可能有迁移或改名。","4. source-coverage.csv 和两个 coverage.json 记录检索边界。源码检索受 GitHub 索引、每个查询最多 1,000 条等限制。超过上限的关键词为 "+", ".join(caps)+"。", "",
      "未逐库复核许可证、构建、假设与定理。物质科学方向需逐条核实。仅在术语中出现量子、晶格、能量等字样的纯数学项目可能误入初筛。"])
    (OUT/"REPORT.md").write_text("\n".join(lines)+"\n")
    with ZipFile(OUT/"atlas-github-survey.zip","w",ZIP_DEFLATED) as z:
        for p in [OUT/"REPORT.md",*(OUT/(n+".csv") for n in ("screen","releases","shortlist","context","revisit","physics","chemistry","materials","quantum-computing","repository-index","source-coverage")),OUT/"lean-coverage.json",OUT/"supplement/readmes-coverage.json"]:
            z.write(p,p.name)


if __name__ == "__main__":
    package()
