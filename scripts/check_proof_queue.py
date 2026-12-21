#!/usr/bin/env python3
"""Validate the optional local proof queue without publishing its contents."""
from __future__ import annotations

import argparse
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT = ROOT / "docs" / "proof-queue.local.md"
REQUIRED = ("ID", "Draft module", "Owner", "Status", "Last checked", "Scope")
STATUSES = {"claimed", "handoff", "pending-verification", "on-hold", "done"}


def check(path: Path) -> list[str]:
    if not path.exists():
        return []
    lines = path.read_text(encoding="utf-8").splitlines()
    errors: list[str] = []
    found = False
    for i, line in enumerate(lines[:-1]):
        if "|" not in line or not re.match(r"^\s*\|?\s*:?-{3,}", lines[i + 1]):
            continue
        header = [part.strip() for part in line.strip().strip("|").split("|")]
        if not set(REQUIRED).issubset(header):
            continue
        found = True
        indexes = {name: header.index(name) for name in REQUIRED}
        for row_number, row in enumerate(lines[i + 2 :], start=i + 3):
            if "|" not in row or not row.strip():
                break
            cells = [part.strip() for part in row.strip().strip("|").split("|")]
            if len(cells) <= max(indexes.values()):
                errors.append(f"{path}:{row_number}: queue row has too few cells")
                continue
            for name in ("ID", "Owner", "Last checked", "Scope"):
                if not cells[indexes[name]]:
                    errors.append(f"{path}:{row_number}: {name} is empty")
            status = cells[indexes["Status"]]
            if status not in STATUSES:
                errors.append(f"{path}:{row_number}: invalid status {status!r}")
    # Older local worklists use a different, deliberately non-public layout.
    # Keep those usable during migration and report them without treating them
    # as an auditable queue.
    if not found:
        print(f"{path}: no auditable queue table found (local-only format)")
    return errors


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--path", type=Path, default=DEFAULT)
    args = parser.parse_args()
    errors = check(args.path)
    for error in errors:
        print(error)
    return 1 if errors else 0


if __name__ == "__main__":
    raise SystemExit(main())
