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
import fcntl
import tempfile
from datetime import datetime, timezone
from functools import lru_cache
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


IMPORT = re.compile(rb"\s*(?:public\s+|meta\s+|private\s+)*import\s+(?:all\s+)?([\w.']+)(?=\s|$)")
COMMENT_TOKEN = re.compile(rb'/-|--|"(?:\\.|[^"\\])*"')
COMMENT_BODY = re.compile(rb"/-|-/")


def without_comments(raw):
    """Remove nested Lean comments while retaining line numbers and token boundaries."""
    parts, start, pos, depth = [], 0, 0, 0
    while match := (COMMENT_BODY if depth else COMMENT_TOKEN).search(raw, pos):
        token = match[0]
        pos = match.end()
        if depth:
            depth += 1 if token == b"/-" else -1
            if not depth:
                parts.append(b"\n" * raw[start:pos].count(b"\n"))
                start = pos
        elif token in (b"--", b"/-"):
            parts.extend((raw[start:match.start()], b" "))
            start = match.start()
            if token == b"--":
                pos = raw.find(b"\n", pos)
                if pos < 0:
                    return b"".join(parts)
                start = pos
            else:
                depth = 1
    if depth:
        raise ValueError("unterminated Lean block comment")
    parts.append(raw[start:])
    return b"".join(parts)


def imports(raw):
    """Modules named in the import header (before the first other command)."""
    text = without_comments(raw)
    pos = re.match(rb"\s*(?:(?:module|prelude)\s+)*", text).end()
    out = []
    while True:
        m = IMPORT.match(text, pos)
        if not m:
            return out
        out.append(m.group(1).decode())
        pos = m.end()


# The local lookup rule shared with check_catalog.local_declaration. It lives here because the sandbox
# runner ships only this script.
THEOREM = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*((?:(?:public|private|protected|nonrec|unsafe|partial|noncomputable)\s+)*)"
                     r"(?:theorem|lemma)\s+([\w'.]+)")
SCOPE = re.compile(r"^\s*(namespace|section|end)\b\s*([\w'.]*)")


def declarations(file):
    """(full name, line, private) for each theorem or lemma in the file."""
    stat = file.stat()
    return _declarations(file, stat.st_mtime_ns, stat.st_size)


@lru_cache(maxsize=4096)
def _declarations(file, modified, size):
    text = without_comments(file.read_bytes()).decode()
    scopes, found = [], []
    for number, row in enumerate(text.splitlines(), 1):
        if match := SCOPE.match(row):
            if match[1] != "end":
                scopes.append(match[2].split(".") if match[1] == "namespace" else [])
            elif scopes:
                scopes.pop()
        elif match := THEOREM.match(row):
            name = match[2]
            full = name.removeprefix("_root_.") if name.startswith("_root_.") else ".".join(sum(scopes, []) + [name])
            found.append((full, number, "private" in match[1].split()))
    return found


def imported_files(file, folder):
    """Reachable files in the same tree, excluding the root module."""
    seen, queue = {file}, [file]
    while queue:
        for module in imports(queue.pop().read_bytes()):
            if not module.startswith(folder.name + "."):
                continue
            path = folder.parent / (module.replace(".", "/") + ".lean")
            if not path.is_file():
                raise ValueError(f"missing import {module}")
            if path not in seen:
                seen.add(path)
                queue.append(path)
    return sorted(seen - {file})


def bound_files(config):
    """Bind both module files and the public declaration of every named target."""
    files = ["lean-toolchain", "lake-manifest.json", "lakefile.toml"]
    statements = {}
    for field in ("challenge_module", "solution_module"):
        module = config[field]
        path = ROOT / (module.replace(".", "/") + ".lean")
        folder = ROOT / module.split(".")[0]
        files.append(str(path.relative_to(ROOT)))
        closure = [(f, declarations(f)) for f in [path, *imported_files(path, folder)]]
        for target in config["theorem_names"]:
            name = target.removeprefix("_root_.")
            hits = [f for f, rows in closure for n, _, private in rows if n == name and not private]
            if len(hits) != 1:
                raise ValueError(f"expected one public declaration of {name} in {module}")
            relative = hits[0].relative_to(folder)
            if field == "challenge_module":
                statements[name] = relative
            elif statements[name] != relative:
                raise ValueError(f"declaration of {name} has no matching statement twin")
            source = str(hits[0].relative_to(ROOT))
            if source not in files:
                files.append(source)
    return files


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
    try:
        files = {path: hashlib.sha256((ROOT / path).read_bytes()).hexdigest()
                 for path in bound_files(config)}
    except (OSError, ValueError) as err:
        files = {}
        accepted = False
        print(f"{tid}: cannot bind receipt: {err}", file=sys.stderr)
    entry = {
        "schema": 1, "id": tid, "config": config,
        "checked_at": datetime.now(timezone.utc).isoformat(),
        "elapsed_seconds": round(time.monotonic() - started, 3),
        "job": os.environ.get("ATLAS_JOB_ID"), "input_sha256": input_hash,
        "files": files,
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


def publish_configs(ids):
    """Serialize publishers and prune only obsolete, generated theory configs."""
    OUT.mkdir(exist_ok=True)
    with (OUT / ".publish.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        current = dict(configs())
        if not current:
            sys.exit("Empty comparator catalogue; refusing to prune configurations")
        missing = sorted(set(ids) - current.keys())
        if missing:
            sys.exit(f"No proved catalogue entry for: {', '.join(missing)}")
        selected = [(tid, current[tid]) for tid in dict.fromkeys(ids or current)]
        for tid, cfg in selected:
            path = OUT / f"{tid}.json"
            content = json.dumps(cfg, indent=2) + "\n"
            if path.is_file() and path.read_text() == content:
                continue
            pending = OUT / f".{uuid4().hex}.tmp"
            pending.write_text(content)
            pending.replace(path)
        for path in OUT.glob("*.json"):
            if path.stem in current or not re.fullmatch(r"[A-Z]+-\d+(?:\.\d+)?", path.stem):
                continue
            if path.is_symlink() or not path.is_file():
                continue
            try:
                data = json.loads(path.read_text())
            except (UnicodeDecodeError, json.JSONDecodeError):
                continue
            if isinstance(data, dict) and set(data) == {
                "challenge_module", "solution_module", "theorem_names", "permitted_axioms"
            }:
                path.unlink()
    return selected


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

    selected = publish_configs(args.ids)
    print(f"{len(selected)} comparator configs in {OUT.relative_to(ROOT)}/")
    if not args.run:
        return

    # A concurrent publication may replace or prune the public config.
    # Lake and the receipt must use the same private snapshot throughout.
    with tempfile.TemporaryDirectory(dir=OUT, prefix=".run-") as directory:
        run_configs(args, selected, Path(directory), input_hash)


def run_configs(args, selected, directory, input_hash):
    failed = []
    for tid, cfg in selected:
        path = directory / f"{tid}.json"
        path.write_text(json.dumps(cfg, indent=2) + "\n")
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
            ok = record_result(args.receipts, tid, cfg, r, started, input_hash)
            if not ok:
                verdict = "UNVERIFIED" if r.returncode == 0 else f"NOT ACCEPTED (exit {r.returncode})"
        print(f"{tid}: {verdict}")
        if not ok:
            failed.append(tid)
            print((r.stdout + r.stderr)[-3000:], file=sys.stderr)
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
