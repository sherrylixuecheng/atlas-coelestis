#!/usr/bin/env python3
"""Audit local proof files against catalogue module and declaration anchors.

This is a read-only inventory.  It deliberately does not infer catalogue
entries, delete files, or change scientific status.  A file is considered
catalogued when its ``Direction.File`` module is named by ``module`` or
``draft_modules``, or when one of its declarations is named by a local
``Coelestis.*`` ``lean`` anchor.
"""

from __future__ import annotations

import argparse
import json
import pathlib
import tomllib

ROOT = pathlib.Path(__file__).resolve().parents[1]


def catalogue_anchors() -> tuple[set[str], set[str]]:
    modules: set[str] = set()
    declarations: set[str] = set()
    for path in sorted((ROOT / "catalog").glob("*.toml")):
        data = tomllib.loads(path.read_text())
        for section in data.values():
            if not isinstance(section, list):
                continue
            for entry in section:
                if not isinstance(entry, dict):
                    continue
                module = entry.get("module")
                if isinstance(module, str):
                    modules.add(module)
                drafts = entry.get("draft_modules")
                if isinstance(drafts, list):
                    modules.update(x for x in drafts if isinstance(x, str))
                lean = entry.get("lean")
                if isinstance(lean, list):
                    for anchor in lean:
                        if isinstance(anchor, str) and anchor.startswith("Coelestis."):
                            declarations.add(anchor.removeprefix("Coelestis.").split("#", 1)[0])
    return modules, declarations


def local_modules() -> list[str]:
    result = []
    base = ROOT / "Coelestis"
    for path in sorted(base.rglob("*.lean")):
        relative = path.relative_to(base).with_suffix("")
        if len(relative.parts) >= 2:
            result.append(".".join(relative.parts))
    return result


def audit() -> dict[str, object]:
    modules, declarations = catalogue_anchors()
    files = local_modules()
    catalogued = modules | declarations
    return {
        "local_files": len(files),
        "catalog_modules": len(modules),
        "catalog_declaration_anchors": len(declarations),
        "without_catalogue_anchor": [m for m in files if m not in catalogued],
        "without_catalogue_module": [m for m in files if m not in modules],
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="emit machine-readable JSON")
    args = parser.parse_args()
    result = audit()
    if args.json:
        print(json.dumps(result, indent=2))
    else:
        print(f"{result['local_files']} local Coelestis files")
        print(f"{len(result['without_catalogue_module'])} lack an exact catalogue module")
        print(f"{len(result['without_catalogue_anchor'])} lack a module or declaration anchor")
        for label in ("without_catalogue_module", "without_catalogue_anchor"):
            print(f"\n{label}")
            for module in result[label]:
                print(f"- {module}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
