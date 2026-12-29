#!/usr/bin/env python3
"""Capture catalogue states in first-parent Git history. Run in a full checkout."""
import json
import re
import tomllib

from check_catalog import ROOT, load
from check_proposition_history import catalogue_files, git


def snapshot(theories):
    statuses, coverage = {}, {}
    for t in theories:
        statuses[t["id"]] = t["status"]
        if t["status"] in ("imported-improved", "imported-statement-extended"):
            coverage[t["id"]] = t["coverage"]
    return {"statuses": statuses, **({"coverage": coverage} if coverage else {})}


def same_state(edition, state):
    return all(edition.get(k, {}) == state.get(k, {}) for k in ("statuses", "coverage"))


def main():
    if git(ROOT, "rev-parse", "--is-shallow-repository").strip() == "true":
        raise SystemExit("A full history is needed for catalogue snapshots.")
    revisions = git(ROOT, "log", "--first-parent", "--reverse", "--format=%H %cs", "--", "catalog/*.toml")
    # The squashed root carries the original, pre-squash catalogue history.
    root = git(ROOT, "rev-list", "--first-parent", "--max-parents=0", "HEAD").strip()
    editions = (json.loads(git(ROOT, "show", f"{root}:site/editions.json"))
                if git(ROOT, "ls-tree", root, "--", "site/editions.json") else [])
    for row in revisions.splitlines():
        commit, date = row.split()
        theories = [t for path, text in catalogue_files(ROOT, commit)
                    if re.fullmatch(r"catalog/[0-9][0-9]_[^/]+\.toml", path)
                    for t in tomllib.loads(text)["theory"]]
        state = snapshot(theories)
        if theories and (not editions or not same_state(editions[-1], state)):
            editions.append(dict(commit=commit, date=date, **state))
    # Archive past states only. The current catalogue is in sky.json and
    # cannot embed the ID of the commit that will contain this file.
    current = snapshot(t for _, data in load() for t in data["theory"])
    if editions and same_state(editions[-1], current):
        editions.pop()
    (ROOT / "site/editions.json").write_text(json.dumps(editions, separators=(",", ":")))
    print([(e["commit"][:7], len(e["statuses"])) for e in editions])


if __name__ == "__main__":
    main()
