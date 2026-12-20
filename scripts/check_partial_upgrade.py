#!/usr/bin/env python3
"""Audit the admission scaffolding for ``proved-partial`` catalogue entries.

This is a structural check. It does not invoke Lean, Lake, the comparator, or
any generator. A report separates missing draft files from missing assembly
files so that a partial parent is not mistaken for a failed proof.

Examples::

    python3.11 scripts/check_partial_upgrade.py
    python3.11 scripts/check_partial_upgrade.py --id PL-12 --json
    python3.11 scripts/check_partial_upgrade.py --strict --id PS-14
"""

from __future__ import annotations

import argparse
import json
import re
import sys
import tomllib
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]


def module_path(prefix: str, module: str) -> Path:
    return ROOT / prefix / Path(*module.split(".")).with_suffix(".lean")


def declaration_name(value: str) -> str:
    return value.rsplit(".", 1)[-1]


def declaration_present(path: Path, value: str) -> bool:
    if not path.is_file():
        return False
    name = re.escape(declaration_name(value))
    return re.search(rf"\b(?:theorem|lemma|def|abbrev)\s+{name}\b", path.read_text()) is not None


def catalog_entries():
    for path in sorted((ROOT / "catalog").glob("[0-9][0-9]_*.toml")):
        data = tomllib.loads(path.read_text())
        for entry in data.get("theory", []):
            if entry.get("status") == "proved-partial":
                yield path, entry


def audit(entry_path: Path, entry: dict) -> dict:
    drafts = []
    for module in entry.get("draft_modules", []):
        files = {
            kind: str(module_path(f"Coelestis{kind}", module).relative_to(ROOT))
            for kind in ("", "Statements", "Test")
        }
        present = {
            kind: (ROOT / path).is_file() for kind, path in files.items()
        }
        drafts.append({"module": module, "files": files, "present": present})

    assembly = None
    module = entry.get("module")
    names = entry.get("lean", [])
    if module:
        paths = {
            kind: module_path(f"Coelestis{kind}", module)
            for kind in ("", "Statements", "Test")
        }
        assembly = {
            "module": module,
            "files": {
                kind: str(path.relative_to(ROOT)) for kind, path in paths.items()
            },
            "present": {kind: path.is_file() for kind, path in paths.items()},
            "declarations": {
                name: {
                    "proof": declaration_present(paths[""], name),
                    "statement": declaration_present(paths["Statements"], name),
                }
                for name in names
            },
        }

    return {
        "catalog": str(entry_path.relative_to(ROOT)),
        "id": entry["id"],
        "name": entry["name"],
        "status": entry["status"],
        "drafts": drafts,
        "assembly": assembly,
    }


def has_error(row: dict) -> bool:
    for draft in row["drafts"]:
        if not all(draft["present"].values()):
            return True
    assembly = row["assembly"]
    if assembly is None:
        return False
    if not all(assembly["present"].values()):
        return True
    return any(
        not result["proof"] or not result["statement"]
        for result in assembly["declarations"].values()
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--id", action="append", dest="ids", help="limit to a catalogue ID")
    parser.add_argument("--json", action="store_true", help="write machine-readable JSON")
    parser.add_argument("--strict", action="store_true", help="exit 1 when a selected row has a gap")
    args = parser.parse_args()

    rows = [audit(path, entry) for path, entry in catalog_entries()]
    if args.ids:
        wanted = set(args.ids)
        rows = [row for row in rows if row["id"] in wanted]
        missing = sorted(wanted - {row["id"] for row in rows})
        if missing:
            print(f"Unknown proved-partial ID(s): {', '.join(missing)}", file=sys.stderr)
            return 2

    gaps = [row for row in rows if has_error(row)]
    if args.json:
        print(json.dumps({"entries": rows, "count": len(rows), "gaps": len(gaps)}, indent=2))
    else:
        print(f"proved-partial entries: {len(rows)}")
        for row in rows:
            draft_missing = sum(
                1 for draft in row["drafts"] if not all(draft["present"].values())
            )
            assembly = row["assembly"]
            if assembly is None:
                assembly_text = "no assembly mapping"
            else:
                missing = [kind for kind, present in assembly["present"].items() if not present]
                bad_names = [name for name, result in assembly["declarations"].items()
                             if not result["proof"] or not result["statement"]]
                assembly_text = "complete" if not missing and not bad_names else (
                    "missing files=" + ",".join(missing) + "; names=" + ",".join(bad_names)
                )
            marker = "GAP" if row in gaps else "ok"
            print(f"{marker:3} {row['id']:6} drafts_missing={draft_missing} assembly={assembly_text}")
        print(f"structural gaps: {len(gaps)}")

    return 1 if args.strict and gaps else 0


if __name__ == "__main__":
    raise SystemExit(main())
