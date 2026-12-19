#!/usr/bin/env python3
"""Capture catalogue states in first-parent Git history. Run in a full checkout."""
import io
import json
import subprocess
import tarfile
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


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
    if git("rev-parse", "--is-shallow-repository").strip() == b"true":
        raise SystemExit("A full history is needed for catalogue snapshots.")
    revisions = git("log", "--first-parent", "--reverse", "--format=%H %cs", "--", "catalog/*.toml")
    # The squashed root carries the original, pre-squash catalogue history.
    root = git("rev-list", "--first-parent", "--max-parents=0", "HEAD").decode().strip()
    editions = (json.loads(git("show", f"{root}:site/editions.json"))
                if git("ls-tree", root, "--", "site/editions.json") else [])
    for row in revisions.decode().splitlines():
        commit, date = row.split()
        theories = []
        with tarfile.open(fileobj=io.BytesIO(git("archive", commit, "catalog"))) as archive:
            for f in archive:
                if f.isfile() and Path(f.name).match("catalog/*.toml"):
                    data = tomllib.loads(archive.extractfile(f).read().decode())
                    theories.extend(data["theory"])
        state = snapshot(theories)
        if theories and (not editions or not same_state(editions[-1], state)):
            editions.append(dict(commit=commit, date=date, **state))
    # Archive past states only. The current catalogue is in sky.json and
    # cannot embed the ID of the commit that will contain this file.
    current = snapshot(
        t for path in (ROOT / "catalog").glob("[0-9]*.toml")
        for t in tomllib.loads(path.read_text())["theory"]
    )
    if editions and same_state(editions[-1], current):
        editions.pop()
    (ROOT / "site/editions.json").write_text(json.dumps(editions, separators=(",", ":")))
    print([(e["commit"][:7], len(e["statuses"])) for e in editions])


if __name__ == "__main__":
    main()
