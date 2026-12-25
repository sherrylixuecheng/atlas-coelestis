#!/usr/bin/env python3
"""Check that every `proved` catalogue entry proves exactly its reviewed statement.

    python3 scripts/comparator.py                  # write comparator/<ID>.json for each proved entry
    python3 scripts/comparator.py --run            # also run `lake comparator` on each (needs Linux + bwrap)
    python3 scripts/comparator.py --run --no-sandbox

For an entry with `module = "QuantumFoundations.Variational"` and `lean = [...]`, the challenge is
`CoelestisStatements.QuantumFoundations.Variational` (the reviewed statement, proved by `sorry`) and the
solution is `Coelestis.QuantumFoundations.Variational` (the proof, same theorem names). `lake comparator`
accepts only if each theorem has the same statement in both, uses no axiom beyond the three below, and
passes the kernel.

`lake comparator` sandboxes the solution build with bubblewrap, which exists only on Linux. On macOS use
`--no-sandbox` (passes `--inadvisably-no-sandbox`): the statement/axiom/kernel checks still run, but a
malicious solution file could tamper with the build, so only CI's sandboxed run counts as admission.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
import re
import subprocess
import sys
import time
import tomllib
from uuid import uuid4
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "comparator"
AXIOMS = ["propext", "Quot.sound", "Classical.choice"]


def configs():
    for f in sorted((ROOT / "catalog").glob("[0-9][0-9]_*.toml")):
        yield from catalog_configs(f.read_text())


def catalog_configs(text):
    for t in tomllib.loads(text)["theory"]:
        if (t["status"] == "proved" or (t["status"] == "proved-partial" and "module" in t)):
            yield t["id"], theory_config(t)


def theory_config(t):
    return {
        "challenge_module": f"CoelestisStatements.{t['module']}",
        "solution_module": f"Coelestis.{t['module']}",
        "theorem_names": t["lean"],
        "permitted_axioms": AXIOMS,
    }


STEPS = ("resolve_dependencies", "build_challenge", "export_challenge",
         "build_solution", "export_solution", "compare_statements", "check_axioms")


def valid_acceptance(data, config):
    """Require the pinned Lake report to cover this exact set of targets."""
    try:
        report = data["report"]
        kernels = report["kernel_reports"]
        return (data["sandboxed"] is True and data["judgement"] == "accepted"
                and all(report["config"][k] == v for k, v in config.items())
                and all(report[k]["judgement"] == "success" for k in STEPS)
                and "Lean default" in kernels
                and all(k["judgement"] == "success" for k in kernels.values()))
    except (KeyError, TypeError, AttributeError):
        return False


def record_result(directory, tid, config, result, started, input_hash):
    try:
        data = json.loads(result.stdout)
    except json.JSONDecodeError:
        data = None
    accepted = result.returncode == 0 and valid_acceptance(data, config)
    files = [ROOT / "lean-toolchain", ROOT / "lake-manifest.json", ROOT / "lakefile.toml"]
    for field in ("challenge_module", "solution_module"):
        files.append(ROOT.joinpath(*config[field].split(".")).with_suffix(".lean"))
    entry = {
        "schema": 1, "id": tid, "config": config,
        "checked_at": datetime.now(timezone.utc).isoformat(),
        "elapsed_seconds": round(time.monotonic() - started, 3),
        "job": os.environ.get("ATLAS_JOB_ID"), "input_sha256": input_hash,
        "files": {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                  if p.is_file() else None for p in files},
        "exit_code": result.returncode, "lake": data, "stderr": result.stderr,
    }
    if data is None:
        entry["unparsed_stdout"] = result.stdout
    entry["accepted"] = accepted and all(entry["files"].values())
    target = directory / f"{tid}-{uuid4().hex}.json"
    pending = target.with_suffix(".tmp")
    with pending.open("x") as f:
        json.dump(entry, f, ensure_ascii=False)
    pending.rename(target)
    return entry["accepted"]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--run", action="store_true", help="run lake comparator on every config")
    ap.add_argument("--no-sandbox", action="store_true", help="pass --inadvisably-no-sandbox (macOS)")
    ap.add_argument("--receipts", type=Path, help="retain sandbox reports for a staged input bundle")
    ap.add_argument("ids", nargs="*", help="only these catalogue ids")
    args = ap.parse_args()
    input_hash = os.environ.get("ATLAS_INPUT_SHA256", "")
    if args.receipts:
        if not args.run or args.no_sandbox or not re.fullmatch("[0-9a-f]{64}", input_hash):
            ap.error("receipts require a sandboxed --run with ATLAS_INPUT_SHA256")
        args.receipts.mkdir(mode=0o700, parents=True, exist_ok=True)

    selected = [(tid, cfg) for tid, cfg in configs() if not args.ids or tid in args.ids]
    missing = sorted(set(args.ids) - {tid for tid, _ in selected})
    if missing:
        print(f"No proved catalogue entry for: {', '.join(missing)}", file=sys.stderr)
        sys.exit(1)
    if args.ids:
        order = {tid: i for i, tid in enumerate(args.ids)}
        selected.sort(key=lambda item: order[item[0]])
    OUT.mkdir(exist_ok=True)
    paths = []
    for tid, cfg in selected:
        path = OUT / f"{tid}.json"
        path.write_text(json.dumps(cfg, indent=2) + "\n")
        paths.append((tid, path))
    print(f"{len(paths)} comparator configs in {OUT.relative_to(ROOT)}/")
    if not args.run:
        return

    failed = []
    for tid, path in paths:
        cmd = ["lake", "comparator", f"--config={path}"] + (["--inadvisably-no-sandbox"] if args.no_sandbox else [])
        if args.receipts:
            cmd.append("--json")
        started = time.monotonic()
        lake_env = os.environ.copy()
        lake_env["PATH"] = str(Path.home() / ".elan" / "bin") + os.pathsep + lake_env.get("PATH", "")
        r = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, env=lake_env)
        verdict = {0: "accepted", 1: "REJECTED", 2: "COULD NOT START"}.get(r.returncode, f"exit {r.returncode}")
        ok = r.returncode == 0
        if args.receipts:
            ok = record_result(args.receipts, tid, json.loads(path.read_text()), r, started, input_hash)
            if not ok:
                verdict = "UNVERIFIED" if r.returncode == 0 else f"NOT ACCEPTED (exit {r.returncode})"
        print(f"{tid}: {verdict}")
        if not ok:
            failed.append(tid)
            print((r.stdout + r.stderr)[-3000:], file=sys.stderr)
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
