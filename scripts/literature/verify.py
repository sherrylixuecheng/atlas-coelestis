"""Check recorded citation evidence against current bibliography and Lean sources."""
import argparse
from collections import Counter
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import check_catalog
from check_proposition_review import expected_records
from literature.lean_refs import inventory
from reference_roles import roles_for

ROOT = check_catalog.ROOT
REVIEWS = ROOT / "literature/reviews"


def digest(obj):
    return sha256(json.dumps(obj, sort_keys=True, ensure_ascii=False).encode()).hexdigest()


@cache
def source_digest(path):
    return sha256((ROOT / path).read_bytes()).hexdigest()


def fingerprint(row, theory, bib, declarations):
    """A review binds one reference and exactly the declarations its reviewer inspected."""
    if not isinstance(row["lean"], list) or len(set(row["lean"])) != len(row["lean"]):
        raise ValueError(f"Invalid reviewed propositions: {row['id']}")
    if row["key"] not in theory.get("ref", []):
        raise ValueError(f"Unlinked citation: {row['id']} {row['key']}")
    sources = {}
    valid = {p["id"] for p in theory.get("propositions", []) if not p.get("retired")}
    valid.update(theory.get("crosslist", []))
    for pid in row["lean"]:
        if pid not in valid or pid not in declarations:
            raise ValueError(f"Wrong proposition for {row['id']}: {pid}")
        _, _, prop, evidence = declarations[pid]
        path = evidence.split("#L")[0]
        sources[pid] = [prop, path, source_digest(path)]
    return digest([row, theory, bib[row["key"]], sources])


def evaluate(rows, theories, bib, declarations, locks, record=False):
    seen, active = set(), set()
    for row in rows:
        tid, key = row["id"], row["key"]
        token = f"{tid}/{key}"
        if token in seen or tid not in theories or row["status"] not in {
                "supported", "partial", "uncertain", "removed"}:
            raise ValueError(f"Invalid or duplicate review: {token}")
        seen.add(token)
        if not all(row[field].strip() for field in ("locator", "scope")):
            raise ValueError(f"Missing evidence: {token}")
        if row["status"] == "removed":
            if key in theories[tid].get("ref", []):
                raise ValueError(f"Removed key still linked: {token}")
            continue
        stamp = fingerprint(row, theories[tid], bib, declarations)
        if row["status"] in {"supported", "partial"} and row["lean"]:
            if record:
                locks.setdefault(token, stamp)
            if locks.get(token) == stamp:
                active.add(token)
    return active


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record-new", action="store_true",
                        help="Bind newly inspected reviews only. Never renew changed evidence.")
    args = parser.parse_args()
    bib, errors = check_catalog.load_bib()
    if errors:
        raise ValueError(errors)
    theories = {t["id"]: t for _, group in check_catalog.load() for t in group["theory"]}
    declarations = dict(expected_records())
    rows = [r for path in sorted(REVIEWS.glob("[ABC].json")) for r in json.loads(path.read_text())]
    path = REVIEWS / "verified.json"
    locks = json.loads(path.read_text()) if path.exists() else {}
    active = evaluate(rows, theories, bib, declarations, locks, args.record_new)
    if args.record_new and not (locks.keys() - active):
        path.write_text(json.dumps(locks, indent=2, sort_keys=True) + "\n")
    evidence = {(r["id"], r["key"], pid): r["status"] for r in rows
                if f"{r['id']}/{r['key']}" in active for pid in r["lean"]}
    meta = REVIEWS / "metadata.json"
    records = json.loads(meta.read_text()) if meta.exists() else {}
    metadata = {k for k, v in records.items() if k in bib and v["fingerprint"] == digest(bib[k])}
    pending = []
    for tid, t in theories.items():
        ids = [p["id"] for p in t.get("propositions", []) if not p.get("retired")]
        ids.extend(t.get("crosslist", []))
        for pid in ids or [None]:
            applicable = [(key, roles_for(t, key, pid)) for key in t.get("ref", [])]
            applicable = [(key, roles) for key, roles in applicable if roles is not None]
            for key, roles in applicable or [(None, [])]:
                state = evidence.get((tid, key, pid), "unchecked" if key else "missing")
                if state != "supported" or key not in metadata:
                    pending.append(dict(id=tid, proposition=pid, key=key, roles=roles, scope=state,
                                        metadata_checked=key in metadata))
    out = ROOT / "build/reference-queue"
    out.mkdir(parents=True, exist_ok=True)
    (out / "pending.json").write_text(json.dumps(pending, ensure_ascii=False, indent=2) + "\n")
    files = list(inventory(theories, bib, declarations))
    (out / "lean-files.json").write_text(json.dumps(files, ensure_ascii=False, indent=2) + "\n")
    print(f"{len(files)} files, {sum(not f['owners'] for f in files)} without direct mappings")
    print(f"{len(theories)} theories, {len(declarations)} declarations, "
          f"{len(metadata)}/{len(bib)} current metadata matches")
    print("Current source/proposition pairs:", dict(Counter(evidence.values())))
    print("Recorded reviews:", dict(Counter(r["status"] for r in rows)))
    print("Pending pairs (including unnumbered theories):", len(pending))
    stale = locks.keys() - active
    if stale:
        raise SystemExit(f"Recheck changed evidence: {sorted(stale)}")


if __name__ == "__main__":
    main()
