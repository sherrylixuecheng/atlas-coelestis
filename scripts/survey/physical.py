"""Build the admission shortlist from inspected physical declarations, never keywords alone."""

import csv
import json
import re

from screen import local, original_public
from sweep import OUT, ROOT

SELECTION = ROOT / "census/survey/physical-selection.local.csv"
FIELDS = ["priority", "repository", "revision", "version", "path", "line", "declaration", "field", "result", "scope"]


def eligible(meta, repo, status):
    return (
        original_public(meta)
        and meta.get("isArchived") is False
        and meta.get("nameWithOwner", "").lower() == repo.lower()
        and (meta.get("licenseInfo") or {}).get("spdxId") in {"MIT", "Apache-2.0"}
        and status in {"reference", "unlisted", "mentioned only", "prior-review", "census"}
    )


def selected(folder, known, records):
    seen = set()
    for row in records:
        repo = row["repository"]
        key = repo.lower()
        status = known.get(key, "unlisted")
        path = folder / "metadata" / (key.replace("/", "+") + ".json")
        if not path.exists() or not eligible(json.loads(path.read_text()), repo, status):
            continue
        identity = (key, row["path"], row["declaration"])
        if identity in seen or not re.fullmatch("(?:[0-9a-f]{40}|[0-9a-f]{64})", row["revision"]):
            raise ValueError(f"Duplicate or invalid pin for {repo}")
        seen.add(identity)
        if not row["result"].strip() or not row["scope"].strip() or not row["path"].endswith(".lean"):
            raise ValueError(f"Missing scientific scope or Lean source for {repo}")
        url = f"https://github.com/{repo}/blob/{row['revision']}/{row['path']}#L{int(row['line'])}"
        yield {**row, "atlas": status, "source": url}


def main():
    supplied = SELECTION.is_file()
    rows = []
    if supplied:
        with SELECTION.open(newline="") as f:
            reader = csv.DictReader(f)
            if reader.fieldnames != FIELDS:
                raise ValueError(f"Invalid selection header in {SELECTION}")
            rows = list(selected(OUT, local(), reader))
    fields = [*FIELDS, "atlas", "source"]
    with (OUT / "physical.csv").open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=fields, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    lines = ["# 物质科学 · 上游入库候选", "",
             "仅收录已定位到具体 Lean 声明的非分叉项目。优先级仅用于安排复验，不能代替科学审核。", ""]
    if not supplied:
        print("No local selection supplied. Skipping declaration screening.")
        lines.append("未提供本地选录表，本次未筛选声明。")
    elif not rows:
        lines.append("本轮精选清单已无待处理的仓库。此处只跟踪精选项目，不代表已覆盖全部 GitHub 仓库或库内所有定理。")
    for priority, label in [("P0", "优先复验"), ("P1", "核查条件与依赖"), ("compare", "先与现有命题对照")]:
        if not any(row["priority"] == priority for row in rows):
            continue
        lines += ["## " + label, ""]
        for row in rows:
            if row["priority"] != priority:
                continue
            version = row["revision"][:10] if row["version"] == "commit" else row["version"]
            lines += [f"### {row['field']} · {row['result']}", "",
                      f"[{row['repository']} · {version} · `{row['declaration']}`]({row['source']})", "",
                      row["scope"], ""]
    (OUT / "physical.md").write_text("\n".join(lines))
    print(len({r["repository"] for r in rows}), "repositories,", len(rows), "declarations")


if __name__ == "__main__":
    main()
