"""Import trusted Linux comparator receipts or check the versioned public ledger."""
import argparse
from datetime import datetime
import hashlib
import json
from pathlib import Path
import re

import comparator

ROOT = comparator.ROOT
LEDGER = ROOT / "catalog/verification/linux.json"


def matches(entry, config):
    """A receipt covers a frozen bundle, never arbitrary later dependencies."""
    if not config or not all(re.fullmatch("[0-9a-f]{64}", entry.get(k, ""))
                             for k in ("input_sha256", "receipt_sha256")):
        return False
    paths = ["lean-toolchain", "lakefile.toml", "lake-manifest.json"]
    paths += [config[k].replace(".", "/") + ".lean" for k in ("solution_module", "challenge_module")]
    # The comparator invocation is defined by lakefile.toml as well as the
    # manifest.  Bind both files to the receipt so changing an import or target
    # cannot leave an old Linux verdict looking current.
    return (entry["toolchain"] == (ROOT / "lean-toolchain").read_text().strip()
            and comparator.valid_acceptance(entry["lake"], config)
            and set(entry["files"]) == set(paths)
            and all((ROOT / p).is_file() and
                    hashlib.sha256((ROOT / p).read_bytes()).hexdigest() == entry["files"][p]
                    for p in paths))


def public_entry(raw, configs):
    data = json.loads(raw)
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
    if not matches(entry, config):
        raise ValueError(f"{tid}: source, statement or build inputs differ")
    return tid, entry


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipts", nargs="*", type=Path, help="trusted accepted JSON receipts")
    args = parser.parse_args()
    configs = dict(comparator.configs())
    records = json.loads(LEDGER.read_text())["verified"] if LEDGER.exists() else {}
    for path in args.receipts:
        tid, new = public_entry(path.read_bytes(), configs)
        if tid not in records or datetime.fromisoformat(new["checked_at"]) >= datetime.fromisoformat(records[tid]["checked_at"]):
            records[tid] = new
    stale = [tid for tid, entry in records.items() if not matches(entry, configs.get(tid))]
    if stale:
        raise SystemExit("Unmatched Linux receipts: " + ", ".join(stale))
    if args.receipts:
        out = dict(schema=1, verifier="Lake Comparator", label="Linux Sandbox Verified",
                   scope="Listed declarations in each frozen bundle only. Human review is separate.",
                   verified=dict(sorted(records.items())))
        tmp = LEDGER.with_suffix(".tmp")
        tmp.write_text(json.dumps(out, indent=2) + "\n")
        tmp.replace(LEDGER)
    print(f"Linux sandbox receipts: {len(records)} matched")


if __name__ == "__main__":
    main()
