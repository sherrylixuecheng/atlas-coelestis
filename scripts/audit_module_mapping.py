#!/usr/bin/env python3
"""Audit local proof files against catalogue module, proposition and import anchors.

This is a read-only inventory. It deliberately does not infer catalogue
entries, delete files, or change scientific status. By default it inspects
tracked ``Coelestis/`` files (pass ``--worktree`` to include untracked drafts)
and distinguishes support modules transitively imported by a catalogued module
from files outside those import closures. Use --json for per-file evidence.
Draft assignments and cached builds are distinct from catalogue ownership.
"""

from __future__ import annotations

import argparse
import json
import pathlib
import re
import subprocess
from collections import defaultdict

import check_catalog as catalog
import comparator
import sandbox_receipts

ROOT = pathlib.Path(__file__).resolve().parents[1]
TREES = ("Coelestis", "CoelestisStatements", "CoelestisTest")
QUEUE_PATH = re.compile(r"(?:Coelestis(?:Statements|Test)?/)([\w/]+)\.lean\b")
QUEUE_MODULE = re.compile(r"[\w.]+")
QUEUE_JSON = re.compile(r"\(\.\./(build/[^\s)#]+\.json)\)")


def catalogue_entries(root):
    for _, data in catalog.load(root):
        yield from data.get("theory", [])


def declaration_anchors(entry):
    anchors = set(entry.get("lean", []))
    anchors.update(prop.get("lean", "") for prop in entry.get("propositions", [])
                   if not prop.get("retired") and "source" not in prop)
    return {anchor.removeprefix("_root_.").split("#", 1)[0] for anchor in anchors
            if anchor.removeprefix("_root_.").startswith("Coelestis.")}


def catalogue_anchors(root: pathlib.Path = ROOT) -> tuple[set[str], set[str]]:
    modules = set()
    declarations = set()
    for entry in catalogue_entries(root):
        if module := entry.get("module"):
            modules.add(module)
        modules.update(entry.get("draft_modules", []))
        declarations.update(anchor.removeprefix("Coelestis.") for anchor in declaration_anchors(entry))
    return modules, declarations


def local_modules(root: pathlib.Path = ROOT, *, worktree: bool = False) -> list[str]:
    base = root / "Coelestis"
    if not worktree and (root / ".git").exists():
        out = subprocess.check_output(
            ["git", "ls-files", "--", "Coelestis"], cwd=root, text=True
        )
        paths = [root / line for line in out.splitlines() if line.endswith(".lean") and (root / line).is_file()]
    else:
        paths = base.rglob("*.lean")
    result = []
    for path in sorted(paths):
        relative = path.relative_to(base).with_suffix("")
        if len(relative.parts) >= 2:
            result.append(".".join(relative.parts))
    return result


def reachable_modules(seeds, imports):
    seen = set(seeds)
    stack = list(seen)
    while stack:
        for target in imports(stack.pop()):
            if target not in seen:
                seen.add(target)
                stack.append(target)
    return seen


def local_import_graph(root):
    imports = {}
    malformed = []

    def targets(module):
        if module not in imports:
            imports[module] = []
            if module.split(".", 1)[0] not in (*TREES, "CoelestisShared", "CoelestisImports"):
                return []
            path = root / (module.replace(".", "/") + ".lean")
            if path.is_file():
                try:
                    imports[module] = comparator.imports(path.read_bytes())
                except (OSError, ValueError):
                    malformed.append(module)
        return imports[module]

    return targets, malformed


def queue_evidence(root, modules):
    mentions = defaultdict(set)
    reports = defaultdict(set)
    for name in ("docs/proof-queue.local.md", "docs/local-proof-backlog.md"):
        path = root / name
        if not path.is_file():
            continue
        section = ""
        for line in path.read_text(encoding="utf-8").splitlines():
            if line.startswith("## "):
                section = line[3:]
            qualified = {path.replace("/", ".") for path in QUEUE_PATH.findall(line)}
            qualified.update(token.removeprefix("Coelestis.") for token in QUEUE_MODULE.findall(line))
            for link in QUEUE_JSON.findall(line):
                if module := local_comparator_module(root, link):
                    qualified.add(module)
                    reports[module].add(link)
            for module in qualified & modules:
                mentions[module].add(f"{name} / {section}")
    folder = root / "build/build-queue"
    pending, results = set(), {}
    if (folder / "pending.txt").is_file():
        pending = {line.split("|", 1)[0].strip().replace("/", ".")
                   for line in (folder / "pending.txt").read_text().splitlines()}
    if (folder / "results.txt").is_file():
        for line in (folder / "results.txt").read_text().splitlines():
            if match := re.fullmatch(r"\S+ (\S+) exit (\d+)", line):
                results[match[1].replace("/", ".")] = int(match[2])
    return mentions, pending, results, reports


def local_comparator_module(root, link):
    """Identify a linked accepted local report without asserting a current source match."""
    path = root / link
    if not path.resolve().is_relative_to((root / "build").resolve()):
        return None
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
        report = data["report"]
        module = report["config"]["solution_module"]
        if (data["judgement"] == "accepted" and data["sandboxed"] is False
                and module.startswith("Coelestis.") and report["config"]["theorem_names"]
                and all(report[k]["judgement"] == "success" for k in comparator.STEPS)
                and report["kernel_reports"]["Lean default"]["judgement"] == "success"):
            return module.removeprefix("Coelestis.")
    except (OSError, ValueError, KeyError, TypeError, AttributeError):
        return None
    return None


def linux_dependency_evidence(root, entries, paths):
    ledger = root / "catalog/verification/linux.json"
    if not ledger.is_file():
        return {}
    records = json.loads(ledger.read_text(encoding="utf-8"))["verified"]
    read = sandbox_receipts.tree_reader(root)
    evidence = defaultdict(list)
    for entry in entries:
        record = records.get(entry["id"], {})
        affected = paths.keys() & record.get("closure", {}).keys()
        if (affected and entry.get("status") in {"proved", "proved-partial"}
                and entry.get("module") and entry.get("lean")):
            if sandbox_receipts.matches(record, comparator.theory_config(entry), read):
                for path in affected:
                    evidence[paths[path]].append(entry["id"])
    return evidence


def audit(root: pathlib.Path = ROOT, *, worktree: bool = False) -> dict[str, object]:
    entries = list(catalogue_entries(root))
    files = local_modules(root, worktree=worktree)
    paths = {module: module.replace(".", "/") + ".lean" for module in files}
    qualified = {f"Coelestis.{module}": module for module in files}
    imports, malformed = local_import_graph(root)
    owners = {entry["module"] for entry in entries if entry.get("module")}
    drafts = defaultdict(list)
    names = set().union(*(declaration_anchors(entry) for entry in entries))
    locations = defaultdict(set)
    for module, path in paths.items():
        try:
            for name, _, private in comparator.declarations(root / "Coelestis" / path):
                if name in names and not private:
                    locations[name].add(module)
        except (OSError, ValueError):
            malformed.append(f"Coelestis.{module}")

    closures = {module: {qualified[name] for name in reachable_modules([f"Coelestis.{module}"], imports)
                         if name in qualified} for module in owners}
    declarations = set()
    for entry in entries:
        for draft in entry.get("draft_modules", []):
            drafts[draft].append(entry["id"])
        for anchor in declaration_anchors(entry):
            matches = locations[anchor] & closures.get(entry.get("module"), set())
            if len(matches) == 1:
                declarations.update(matches)
    anchored = owners | declarations
    reachable = set().union(*closures.values())
    root_imports = {tree: set(imports(tree)) for tree in TREES}
    root_reachable = {tree: reachable_modules([tree], imports) for tree in TREES}
    mentions, pending, results, reports = queue_evidence(root, set(files))
    candidates = [module for module in files if module not in anchored]
    linux = linux_dependency_evidence(root, entries, {f"Coelestis/{paths[m]}": m for m in candidates})
    tracked = set(local_modules(root)) if worktree else set(files)
    rows = []
    for module in candidates:
        relative = paths[module]
        rows.append({
            "module": module,
            "tracked": module in tracked,
            "statement": (root / "CoelestisStatements" / relative).is_file(),
            "test": (root / "CoelestisTest" / relative).is_file(),
            "direct_aggregate_imports": [tree for tree in TREES if f"{tree}.{module}" in root_imports[tree]],
            "reachable_from_aggregates": [tree for tree in TREES if f"{tree}.{module}" in root_reachable[tree]],
            "catalogue_import_support": module in reachable,
            "draft_for": sorted(drafts[module]),
            "queue_mentions": sorted(mentions[module]),
            "legacy_build_queue_listed": module in pending,
            "historical_build_queue_exit": results.get(module),
            "olean_present": (root / ".lake/build/lib/lean/Coelestis" / relative).with_suffix(".olean").is_file(),
            "linked_local_comparator_acceptances": sorted(reports[module]),
            "linux_receipt_dependency_for": sorted(linux.get(module, [])),
        })
    return {
        "local_files": len(files),
        "catalog_modules": len(owners),
        "catalog_declaration_anchors": len(names),
        "without_catalogue_module": [m for m in files if m not in owners],
        "without_catalogue_anchor": candidates,
        "unimported_orphans": [m for m in files if m not in reachable],
        "source_read_or_parse_errors": sorted(set(malformed)),
        "unanchored_modules": rows,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="emit machine-readable JSON")
    parser.add_argument("--worktree", action="store_true", help="include untracked worktree files")
    args = parser.parse_args()
    result = audit(worktree=args.worktree)
    if args.json:
        print(json.dumps(result, indent=2))
    else:
        print(f"{result['local_files']} local Coelestis files")
        print(f"{len(result['without_catalogue_module'])} lack an exact catalogue module")
        print(f"{len(result['without_catalogue_anchor'])} lack a direct module or declaration anchor")
        print(f"{len(result['unimported_orphans'])} lie outside catalogue module import closures")
        for label in ("unimported_orphans", "without_catalogue_anchor"):
            print(f"\n{label}")
            for module in result[label]:
                print(f"- {module}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
