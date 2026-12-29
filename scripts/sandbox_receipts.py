"""Import trusted Linux comparator receipts, check the public ledger or write its gap list."""
import argparse
from datetime import datetime
from functools import lru_cache
import hashlib
import io
import json
from pathlib import Path
import re
import sys
import tarfile
import tomllib

import comparator

ROOT = comparator.ROOT
LEDGER = ROOT / "catalog/verification/linux.json"
GAP_LIST = ROOT / "docs/linux-comparator-receipts.md"


# Packages pinned by lake-manifest.json; their modules are covered by the manifest hash.
PINNED = {"Mathlib", "Lean", "Init", "Std", "Lake", "Aesop", "Batteries", "Qq", "ProofWidgets",
          "Plausible", "ImportGraph", "LeanSearchClient", "Cli"}
LAKEFILE_KEY = "lakefile.toml#closure"


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def _owns(lib, module, path):
    """Lake's isLocalModule: a root is a name prefix of the module, or a glob matches it."""
    src = lib.get("srcDir", ".").strip("/")
    if src not in (".", "") and not path.startswith(src + "/"):
        return False
    if src in (".", "") and path.startswith("vendor/"):
        return False
    parts = module.split(".")
    for root in lib.get("roots", [lib["name"]]):
        r = root.split(".")
        if parts[:len(r)] == r:
            return True
    for glob in lib.get("globs", []):
        base, star = (glob[:-2], glob[-1]) if glob.endswith((".*", ".+")) else (glob, "")
        b = base.split(".")
        if parts == b and star != "+" or star and parts[:len(b)] == b and len(parts) > len(b):
            return True
    return False


@lru_cache(maxsize=2)
def lake_settings(raw):
    return tomllib.loads(raw.decode())


def closure(config, read):
    """Hashes of everything a comparator verdict depends on: the toolchain, the manifest,
    the lakefile settings that govern the closure, and every local Lean file the challenge
    and solution modules import, transitively. `read(path)` returns bytes or None."""
    lakefile = lake_settings(read("lakefile.toml"))
    libs = lakefile.get("lean_lib", [])
    dirs = sorted({lib.get("srcDir", ".").strip("/") or "." for lib in libs})
    files = {k: sha(read(k)) for k in ("lean-toolchain", "lake-manifest.json")}
    owners, pending, seen = set(), [config[k] for k in ("challenge_module", "solution_module")], set()
    while pending:
        module = pending.pop()
        if module in seen:
            continue
        seen.add(module)
        rel = module.replace(".", "/") + ".lean"
        found = [(f"{d}/{rel}" if d != "." else rel) for d in dirs]
        found = [(f, raw) for f in found if (raw := read(f)) is not None]
        if not found:
            if module.split(".")[0] in PINNED:
                continue
            raise ValueError(f"cannot resolve import {module}")
        if len({raw for _, raw in found}) != 1:
            raise ValueError(f"ambiguous import {module}")
        path, raw = found[0]
        files[path] = sha(raw)
        owners.update(i for i, lib in enumerate(libs) if _owns(lib, module, path))
        pending.extend(comparator.imports(raw))
    settings = {k: v for k, v in lakefile.items() if k != "lean_lib"}
    settings["lean_lib"] = [libs[i] for i in sorted(owners)]
    files[LAKEFILE_KEY] = sha(json.dumps(settings, sort_keys=True).encode())
    return files


def tree_reader(root=None):
    root = root or ROOT
    cache = {}

    def read(path):
        if path not in cache:
            file = root / path
            cache[path] = file.read_bytes() if file.is_file() else None
        return cache[path]
    return read


class FrozenBundle:
    """Hash and inspect the same bytes, even if the archive path is replaced."""
    def __init__(self, path):
        raw = path.read_bytes()
        self.digest = sha(raw)
        with tarfile.open(fileobj=io.BytesIO(raw)) as tar:
            self.files = {m.name: tar.extractfile(m).read() for m in tar if m.isfile()
                          and (m.name.endswith(".lean") or m.name in
                               ("lakefile.toml", "lean-toolchain", "lake-manifest.json"))}


    def __call__(self, path):
        return self.files.get(path)


def bundle_reader(bundle):
    return FrozenBundle(bundle)


def direct_match(entry, config):
    paths = comparator.bound_files(config)
    return entry["files"] == {p: sha((ROOT / p).read_bytes()) for p in paths}


def matches(entry, config, read=None):
    """Only a verified dependency closure counts toward current coverage."""
    try:
        if (not config or not all(re.fullmatch("[0-9a-f]{64}", entry[k])
                                  for k in ("input_sha256", "receipt_sha256"))
                or entry["toolchain"] != (ROOT / "lean-toolchain").read_text().strip()
                or not comparator.valid_acceptance(entry["lake"], config)):
            return False
        return "closure" in entry and closure(config, read or tree_reader()) == entry["closure"]
    except (OSError, ValueError, KeyError, TypeError, AttributeError):
        return False


def public_entry(raw, configs, bundle=None):
    data = json.loads(raw)
    if not isinstance(bundle, FrozenBundle) or data["input_sha256"] != bundle.digest:
        raise ValueError("receipt requires its matching frozen --bundle")
    tid = data["id"]
    config = configs.get(tid)
    if (not config or data["schema"] != 1 or data["exit_code"] != 0 or data["accepted"] is not True
            or data["config"] != config or not comparator.valid_acceptance(data["lake"], config)):
        raise ValueError(f"{tid}: not an accepted sandbox receipt for these declarations")
    # Whitelist fields. Never copy stdout, stderr, runner paths or job metadata.
    report = data["lake"]["report"]
    checks = {k: {"judgement": report[k]["judgement"]} for k in comparator.STEPS}
    checks["config"] = config
    checks["kernel_reports"] = {"Lean default": {"judgement": report["kernel_reports"]["Lean default"]["judgement"]}}
    entry = dict(checked_at=data["checked_at"], files=data["files"], input_sha256=data["input_sha256"],
                 receipt_sha256=hashlib.sha256(raw).hexdigest(), toolchain=(ROOT / "lean-toolchain").read_text().strip(),
                 lake=dict(sandboxed=True, judgement="accepted", report=checks))
    if not direct_match(entry, config):
        raise ValueError(f"{tid}: source, statement or build inputs differ")
    entry["closure"] = closure(config, bundle)
    if not matches(entry, config):
        raise ValueError(f"{tid}: dependency closure differs from the verified bundle")
    del entry["files"]
    return tid, entry


def gap_list(configs, records):
    """Markdown list of comparator targets, in catalogue order, with no matching receipt."""
    read = tree_reader()
    missing = [tid for tid, config in configs if not (tid in records and matches(records[tid], config, read))]
    return "\n".join([
        "# Linux comparator receipts", "",
        "> This is an automatically collected gap list. Local comparator runs are not Linux sandbox receipts "
        "and are intentionally excluded.", "",
        "- Checked with `python3 scripts/sandbox_receipts.py`",
        f"- Missing Linux receipts: **{len(missing)}**",
        "- No receipt or catalogue status was changed by this report.", "",
        "## Missing theory IDs", "",
        *(f"- `{tid}`" for tid in missing), ""])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipts", nargs="*", type=Path, help="trusted accepted JSON receipts")
    parser.add_argument("--bundle", type=Path,
                        help="frozen project.tar.gz the receipts were made from; its sha256 must equal "
                             "each receipt's input_sha256. Required for import and rebind")
    parser.add_argument("--rebind", action="store_true",
                        help="convert ledger entries that still use the five-file binding to closures; "
                             "requires --bundle and checks every input_sha256 against it")
    parser.add_argument("--gap-list", action="store_true",
                        help="write docs/linux-comparator-receipts.md from the ledger; imports nothing")
    args = parser.parse_args()
    if args.gap_list and args.receipts:
        parser.error("--gap-list takes no receipts")
    if (args.receipts or args.rebind) and not args.bundle:
        parser.error("import and rebind require --bundle")
    records = json.loads(LEDGER.read_text())["verified"] if LEDGER.exists() else {}
    if args.gap_list:
        GAP_LIST.write_text(gap_list(list(comparator.configs()), records))
        print(f"Wrote {GAP_LIST}")
        return
    configs = dict(comparator.configs())
    bundle = bundle_reader(args.bundle) if args.bundle else None
    current = tree_reader()
    if args.rebind:
        for tid, entry in records.items():
            if ("files" in entry and entry["input_sha256"] == bundle.digest
                    and tid in configs and direct_match(entry, configs[tid])):
                entry["closure"] = closure(configs[tid], bundle)
                del entry["files"]
        # The five-file binding missed changes to imported modules; drop entries whose
        # verified closure no longer equals the working tree, so they are rerun.
        for tid in [t for t, e in records.items() if "closure" in e and not matches(e, configs.get(t), current)]:
            print(f"dropped {tid}: an imported module changed since the verified bundle", file=sys.stderr)
            del records[tid]
    skipped = 0
    for path in args.receipts:
        try:
            raw = path.read_bytes()
            tid, new = public_entry(raw, configs, bundle)
            newer = tid not in records or (datetime.fromisoformat(new["checked_at"])
                                           >= datetime.fromisoformat(records[tid]["checked_at"]))
        except (OSError, ValueError, KeyError, TypeError, AttributeError) as err:
            # ValueError covers malformed JSON and dates; the others, missing or mistyped fields.
            print(f"skipped {path}: {type(err).__name__}: {err}", file=sys.stderr)
            skipped += 1
            continue
        if newer:
            records[tid] = new
    if skipped:
        print(f"Skipped {skipped} of {len(args.receipts)} receipts", file=sys.stderr)
    if args.receipts and skipped == len(args.receipts):
        raise SystemExit("No valid receipts to import")
    stale = [tid for tid, entry in records.items() if not (args.rebind and "files" in entry and "closure" not in entry)
             and not matches(entry, configs.get(tid), current)]
    if stale:
        raise SystemExit("Unmatched Linux receipts: " + ", ".join(stale))
    if args.receipts or args.rebind:
        out = dict(schema=1, verifier="Lake Comparator", label="Linux Sandbox Verified",
                   scope="Listed declarations in each frozen bundle only. Human review is separate.",
                   verified=dict(sorted(records.items())))
        tmp = LEDGER.with_suffix(".tmp")
        tmp.write_text(json.dumps(out, indent=2) + "\n")
        tmp.replace(LEDGER)
    print(f"Linux sandbox receipts: {sum(1 for e in records.values() if 'closure' in e)} matched")


if __name__ == "__main__":
    main()
