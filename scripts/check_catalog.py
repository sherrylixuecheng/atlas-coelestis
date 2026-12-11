"""Validate catalog/*.toml and print per-direction coverage.

    python3 scripts/check_catalog.py [--formalchem PATH/TO/formalization.yaml] [--lean-dft PATH/TO/lean_dft]

`from` entries are `FormalChem:<registry id>` or `<library>:<Module.Path>` (a module or a directory) for a
library whose plan in census/libraries.toml is vendored, require or porting, optionally followed by
`#<theorem>` when the file holds several catalogue results; lean_dft paths are checked only with
--lean-dft, other libraries' paths under vendor/<id>/ or .lake/packages/<id>/.
FormalChem ids are checked against vendor/FormalChem/formalization.yaml (or --formalchem): each must exist and the registry entries no catalogue imports are
listed; with --lean-dft, every lean_dft module path must exist.  Exits non-zero on any error.
"""
import argparse
import re
import sys
import tomllib
from collections import Counter
from pathlib import Path

import graph

ROOT = Path(__file__).resolve().parent.parent
STATUS = {"todo", "stated", "proved", "disputed", "imported", "imported-partial", "imported-statement"}
SETTING = {"finite-dim", "discrete", "continuum", "assumption-based"}
REQUIRED = {"id", "name", "who", "year", "setting", "status"}
OPTIONAL = {"contribution", "from", "depends", "generalizes", "approximates", "equivalent", "note", "ref", "module", "lean", "reviewed", "by"}
# A `proved` entry names its module (`QuantumFoundations.Variational`) and theorems (`lean`). The statement
# is CoelestisStatements/<module>.lean, the proof Coelestis/<module>.lean, with the same theorem names;
# `lake comparator` (scripts/comparator.py) checks that the proofs prove exactly the statements.


def load_bib(folder=ROOT / "catalog" / "refs"):
    """key -> fields from catalog/refs/*.bib. One `field = {value},` per line, as the files are written."""
    bib, errors = {}, []
    for f in sorted(folder.glob("*.bib")):
        for chunk in re.split(r"^@", f.read_text(), flags=re.M)[1:]:
            head, _, body = chunk.partition("\n")
            key = head.partition("{")[2].rstrip(",").strip()
            fields = {k.lower(): v.strip() for k, v in
                      re.findall(r"^\s*(\w+)\s*=\s*[{\"](.*)[}\"],?\s*$", body, re.M)}
            if not any(fields.get(k) for k in ("doi", "eprint", "isbn")):
                errors.append(f"{f.name}:{key}: needs a doi, eprint (arXiv) or isbn")
            if key in bib and bib[key] != fields:
                errors.append(f"{f.name}:{key}: defined twice with different fields")
            bib[key] = fields
    return bib, errors


# A library can be named in `from` once its code is here: vendored, required, or being ported.
IMPORTED = {"vendored", "require", "porting"}


def imported_libraries():
    """library id -> source folders to look for modules in (vendor/<id>, .lake/packages/<id>)."""
    libs = tomllib.loads((ROOT / "census" / "libraries.toml").read_text())["library"]
    return {l["id"]: [ROOT / "vendor" / l["id"], ROOT / ".lake" / "packages" / l["id"]]
            for l in libs if l["plan"] in IMPORTED}


def module_exists(folders, module):
    rel = module.replace(".", "/")
    return any((d / rel).with_suffix(".lean").is_file() or (d / rel).is_dir() for d in folders)


def formalchem_registry(path=ROOT / "vendor" / "FormalChem" / "formalization.yaml"):
    """FormalChem registry id -> path (a .lean file or a directory), in registry order."""
    return dict(re.findall(r"^  - id: (\S+)\n(?:    .*\n)*?    path: (\S+)", path.read_text(), re.M))


def load():
    files = sorted((ROOT / "catalog").glob("[0-9][0-9]_*.toml"))
    return [(f, tomllib.loads(f.read_text())) for f in files]


def check_proved(where, t):
    """The statement and proof files exist and both declare every listed theorem."""
    errors = []
    if not t.get("module") or not t.get("lean"):
        return [f"{where}: a proved entry needs `module` and `lean`"]
    for lib in ("CoelestisStatements", "Coelestis"):
        path = ROOT / lib / (t["module"].replace(".", "/") + ".lean")
        if not path.is_file():
            errors.append(f"{where}: missing {path.relative_to(ROOT)}")
            continue
        text = path.read_text()
        for name in t["lean"]:
            short = name.rsplit(".", 1)[-1]
            if not re.search(rf"^theorem {re.escape(short)}\b", text, re.M):
                errors.append(f"{where}: {path.relative_to(ROOT)} declares no theorem {short}")
    return errors


def check(catalogs, registry=None, lean_dft=None):
    errors, ids, entries = [], {}, []
    sources = imported_libraries()
    bib, bib_errors = load_bib()
    errors += bib_errors
    for f, cat in catalogs:
        if cat.get("direction") != int(f.name[:2]):
            errors.append(f"{f.name}: direction {cat.get('direction')} does not match the file name")
        if cat.get("phase") not in (1, 2, 3, 4):
            errors.append(f"{f.name}: phase must be 1-4 (see ROADMAP.md)")
        for key in ("title", "namespace", "theory"):
            if key not in cat:
                errors.append(f"{f.name}: missing {key}")
        for t in cat.get("theory", []):
            where = f"{f.name}:{t.get('id', '?')}"
            if missing := REQUIRED - t.keys():
                errors.append(f"{where}: missing {sorted(missing)}")
            if extra := t.keys() - REQUIRED - OPTIONAL:
                errors.append(f"{where}: unknown keys {sorted(extra)}")
            if t.get("id") in ids:
                errors.append(f"{where}: duplicate id (also in {ids[t['id']]})")
            ids[t.get("id")] = f.name
            if t.get("status") not in STATUS:
                errors.append(f"{where}: status {t.get('status')!r} not in {sorted(STATUS)}")
            if t.get("setting") not in SETTING:
                errors.append(f"{where}: setting {t.get('setting')!r} not in {sorted(SETTING)}")
            if str(t.get("status", "")).startswith("imported") and not t.get("from"):
                errors.append(f"{where}: an imported status needs a non-empty `from`")
            if t.get("from") and not (str(t.get("status", "")).startswith("imported") or t.get("status") == "proved"):
                errors.append(f"{where}: `from` is only for imported entries or proofs built on the source")
            if "contribution" in t:
                if t.get("status") != "proved" or t["contribution"] not in ("direct", "derived", "wrapper", "prior-project"):
                    errors.append(f"{where}: invalid local proof contribution")
                if t["contribution"] == "wrapper" and not t.get("from"):
                    errors.append(f"{where}: a wrapper needs its upstream source")
            if t.get("status") == "proved":
                errors += check_proved(where, t)
            ref = t.get("ref", [])
            if not isinstance(ref, list):
                errors.append(f"{where}: `ref` is a list of keys in catalog/refs/*.bib")
            else:
                errors += [f"{where}: ref {k!r} is not in catalog/refs/*.bib" for k in ref if k not in bib]
            for src in t.get("from", []):
                repo, _, entry = src.partition(":")
                entry = entry.partition("#")[0]
                if repo not in sources or not entry:
                    errors.append(f"{where}: `from` entry {src!r} is not <library>:<Module> for a library "
                                  "imported per census/libraries.toml (FormalChem uses its registry ids)")
                elif repo not in ("FormalChem", "lean_dft") and not module_exists(sources[repo], entry):
                    errors.append(f"{where}: {repo} has no module or directory {entry}")
                elif repo == "FormalChem" and registry is not None and entry not in registry:
                    errors.append(f"{where}: {entry} is not in the FormalChem registry")
                elif repo == "lean_dft" and lean_dft is not None:
                    path = lean_dft / entry.replace(".", "/")
                    if not (path.with_suffix(".lean").is_file() or path.is_dir()):
                        errors.append(f"{where}: lean_dft has no module or directory {entry}")
            entries.append((cat.get("direction"), cat.get("title"), t, cat.get("phase")))
    if not errors:  # links between theories: see scripts/graph.py
        errors += graph.check_links({t["id"]: {**t, "dir": d} for d, _, t, _ in entries})[0]
    return errors, entries


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--formalchem", type=Path, help="FormalChem formalization.yaml (default: the vendored copy)")
    ap.add_argument("--lean-dft", type=Path, help="lean_dft checkout")
    args = ap.parse_args()
    registry = None
    formalchem = args.formalchem or ROOT / "vendor/FormalChem/formalization.yaml"
    if formalchem.is_file():
        registry = list(formalchem_registry(formalchem))
    errors, entries = check(load(), registry, args.lean_dft)

    print(f"{'ph':>2} {'dir':>3}  {'title':45} {'total':>5} {'proved':>6} {'imported':>8} {'todo':>4}")
    by_dir = {}
    for d, title, t, ph in entries:
        by_dir.setdefault((ph, d, title), Counter())[t["status"]] += 1
    for (ph, d, title), c in sorted(by_dir.items()):
        imported = sum(v for k, v in c.items() if k.startswith("imported"))
        print(f"{ph:>2} {d:>3}  {title:45} {sum(c.values()):>5} {c['proved']:>6} {imported:>8} {c['todo']:>4}")
    unverified = sum(1 for _, _, t, _ in entries if not t.get("ref"))
    print(f"\n{len(entries)} theories; {unverified} without a verified reference.")
    if registry is not None:
        used = {s.partition(":")[2].partition("#")[0] for _, _, t, _ in entries for s in t.get("from", []) if s.startswith("FormalChem:")}
        unmapped = [r for r in registry if r not in used]
        print(f"FormalChem registry: {len(registry)} entries, {len(unmapped)} not imported by any catalogue:")
        for r in unmapped:
            print(f"  {r}")
    awaiting = [t["id"] for _, _, t, _ in entries if t["status"] in ("stated", "proved") and not t.get("reviewed")]
    if awaiting:
        print(f"Awaiting statement review ({len(awaiting)}): {', '.join(awaiting)}")
    for e in errors:
        print(f"ERROR {e}", file=sys.stderr)
    sys.exit(1 if errors else 0)


if __name__ == "__main__":
    main()
