"""Audit vendored files using Lake's import parser, without elaborating upstream code."""
import argparse
import csv
import json
from pathlib import Path
import re
import subprocess
import tomllib

import check_catalog as catalog
from vendor_declaration_census import linked_files
from check_site_data import js_object, remote_choices, remote_path

ROOT = catalog.ROOT


def closure(graph, roots):
    reached, pending = set(), list(roots)
    while pending:
        module = pending.pop()
        if module not in reached:
            reached.add(module)
            pending.extend(graph.get(module, ()))
    return reached


def target_modules(modules, targets):
    """Include explicit Lake targets as well as submodule and namespace globs."""
    result = set()
    for target in targets:
        for spec in target.get("globs", target.get("roots", [target["name"]])):
            if spec.endswith((".+", ".*")):
                result.update(m for m in modules if m.startswith(spec[:-1]))
                if spec.endswith(".*"):
                    result.add(spec[:-2])
            else:
                result.add(spec)
    return result & modules.keys()


def headers(files):
    result = subprocess.run(["lean", "--run", "scripts/ImportHeaders.lean"], cwd=ROOT,
                            input="".join(f"{path}\n" for path in files), text=True,
                            stdout=subprocess.PIPE, check=True)
    return dict(zip(files, map(json.loads, result.stdout.splitlines()), strict=True))


def inventory(targets):
    folders = {ROOT / t["srcDir"] for t in targets if "srcDir" in t}
    modules = {}
    for file in sorted((ROOT / "vendor").rglob("*.lean")):
        folder = next((d for d in file.parents if d in folders), None)
        if folder is None:
            raise ValueError(f"No Lake source directory for {file}")
        name = ".".join(file.relative_to(folder).with_suffix("").parts)
        if name in modules:
            raise ValueError(f"Ambiguous module {name}: {file} and {modules[name]}")
        modules[name] = file
    return modules


def site_files():
    js = ROOT / "site/js"
    choices = remote_choices((js / "metamorphosis.js").read_text())
    files = {ROOT / "vendor/lean_dft" / remote_path(m) for m, _, _ in choices}
    entries = js_object(js / "concordance.js", "const concordance = ")
    files.update(ROOT / "vendor" / item["lib"] / item["path"]
                 for item in entries.values() if item["lib"] != "Mathlib")
    return files


def audit(report=None):
    targets = tomllib.loads((ROOT / "lakefile.toml").read_text())["lean_lib"]
    modules = inventory(targets)
    local = sorted(ROOT.glob("Coelestis*.lean"))
    for directory in ROOT.glob("Coelestis*"):
        if directory.is_dir():
            local.extend(directory.rglob("*.lean"))
    originals = {file: file.read_text() for file in catalog.import_roots(ROOT)}
    parsed = headers([*modules.values(), *local])
    if originals != {file: file.read_text() for file in catalog.import_roots(ROOT)}:
        raise ValueError("Import root changed during audit. Run again.")
    graph = {name: set(parsed[file]) & modules.keys() for name, file in modules.items()}
    registry = catalog.Registry(catalog.formalchem_registry())
    registry.folder = ROOT / "vendor/FormalChem"
    sources = {src for _, group in catalog.load() for t in group["theory"] for src in t.get("from", [])}
    files = linked_files(sources, catalog.imported_libraries(), registry)
    anchors = {m for m, path in modules.items() if path in files}
    local_imports = {m for file in local if file not in originals for m in parsed[file] if m in modules}
    site = site_files()
    if missing := site - set(modules.values()):
        raise ValueError(f"Unresolved site sources: {sorted(missing)}")
    references = {m for m, path in modules.items() if path in site}
    required = closure(graph, anchors | local_imports | references)
    direct, redundant = set(), set()
    for root, original in originals.items():
        written = re.findall(r"^import\s+(\S+)", original, re.M)
        if written != [m for m in parsed[root] if m != "Init"]:
            raise ValueError(f"{root.name}: Lean did not parse the listed imports. Check for a misplaced module docstring.")
        batch = set(written)
        if len(written) != len(batch) or batch & direct:
            raise ValueError(f"Duplicate vendor imports in {root.name}")
        if batch - modules.keys():
            raise ValueError(f"Unresolved vendor imports: {sorted(batch - modules.keys())}")
        indirect = closure(graph, {dep for m in batch for dep in graph[m]})
        cuts = (batch & indirect) - anchors
        if closure(graph, batch - cuts) != closure(graph, batch):
            raise ValueError("Import cycle or incomplete dependency graph")
        direct.update(batch)
        redundant.update(cuts)
    built = closure(graph, direct | local_imports)
    import_only = built - required
    targets_only = closure(graph, target_modules(modules, targets)) - required - built
    orphan = modules.keys() - required - built - targets_only
    print(f"{len(modules)} vendor modules, {len(anchors)} catalogue anchors, "
          f"{len(required)} in catalogue/local/site closure, {len(targets_only)} Lake-only, "
          f"{len(import_only)} import-only, {len(orphan)} unreferenced, {len(redundant)} redundant direct imports")
    if report:
        report.parent.mkdir(parents=True, exist_ok=True)
        with report.open("w", newline="", encoding="utf-8") as stream:
            writer = csv.writer(stream, delimiter="\t")
            writer.writerow(["module", "file", "usage", "import_root"])
            for m, file in sorted(modules.items()):
                usage = ("catalogue" if m in anchors else "local" if m in local_imports
                         else "site" if m in references else "dependency" if m in required else "import-only" if m in built
                         else "lake-only" if m in targets_only else "unreferenced")
                root_role = "redundant" if m in redundant else "direct" if m in direct else ""
                writer.writerow([m, file.relative_to(ROOT), usage, root_role])
    if redundant or orphan or import_only:
        raise ValueError("Check duplicate imports, unnecessary roots or unreferenced files. "
                         "Use --report build/vendor-imports.tsv for details.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", type=Path)
    try:
        audit(parser.parse_args().report)
    except ValueError as error:
        raise SystemExit(str(error))
