"""Combine discipline screens without treating repository matches as theorem matches."""
import csv
import json
import re
import tempfile
import tomllib
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
FOLDER = ROOT / "census/survey"
FIELDS = ("repository", "discipline", "decision", "reason", "evidence", "license")
REVIEWED_DECISIONS = {
    "admitted-selected",
    "exclude-no-physical-lean-result",
    "hold-insufficient-evidence",
    "review-possible-overlap",
    "merge-pending",
}


def collect(folder):
    rows = defaultdict(list)
    for area in ("chem", "physics", "materials"):
        with (folder / f"{area}-screen.csv").open(newline="", encoding="utf-8") as f:
            seen = set()
            for row in csv.DictReader(f):
                key = row["repository"].strip().casefold()
                if not key or key in seen:
                    raise ValueError(f"Duplicate or empty repository in {area}: {key}")
                seen.add(key)
                rows[key].append({**{k: row[k] for k in FIELDS if k != "discipline"}, "discipline": area,
                                  "screen_revision": row.get("revision", ""), "screen_release": row.get("release", "")})
    return rows


def retain_reviews(rows, path):
    """Keep explicit admission dispositions when refreshing discovery screens."""
    if not path.exists():
        return
    with path.open(newline="", encoding="utf-8") as f:
        for row in csv.DictReader(f):
            if row["decision"] not in REVIEWED_DECISIONS:
                continue
            key = row["repository"].strip().casefold()
            fresh = rows[key]
            review = {field: row[field] for field in FIELDS}
            for index, candidate in enumerate(fresh):
                if candidate["discipline"] == review["discipline"]:
                    fresh[index] = {**candidate, **review}
                    break
            else:
                fresh.append({**review, "screen_revision": row.get("screen_revision", ""),
                              "screen_release": row.get("screen_release", "")})


def repo_key(url):
    match = re.match(r"https?://github\.com/([\w.-]+/[\w.-]+)", url)
    return match[1].lower().removesuffix(".git") if match else ""


def admissions(root, libraries=None):
    if libraries is None:
        libraries = tomllib.loads((root / "census/libraries.toml").read_text())["library"]
    by_id = {lib["id"]: lib for lib in libraries}
    result = defaultdict(lambda: {"libraries": set(), "plans": set(), "theories": set(), "propositions": set()})
    for lib in libraries:
        key = repo_key(lib["repo"])
        if key:
            result[key]["libraries"].add(lib["id"])
            result[key]["plans"].add(lib["plan"])
    for path in (root / "catalog").glob("*.toml"):
        for theory in tomllib.loads(path.read_text()).get("theory", []):
            for source in theory.get("from", []):
                lib = by_id.get(source.partition(":")[0])
                if not lib or not theory["status"].startswith("imported"):
                    continue
                entry = result[repo_key(lib["repo"])]
                entry["theories"].add(theory["id"])
            for prop in theory.get("propositions", []):
                source = prop.get("source", "")
                lib = by_id.get(source.partition(":")[0])
                if lib and not prop.get("retired"):
                    result[repo_key(lib["repo"])]["propositions"].add(prop["id"])
    return result


EXPORT_FIELDS = ("repository", "source_url", "library_ids", "library_plans", "recorded_license",
                 "version_pin", "commit", "pinned_source", "local_attribution", "atlas_import",
                 "theory_ids", "proposition_ids", "origin")
USED = {"vendored", "require"}
EXTRA = ("origin", "screen_revision", "screen_release", *EXPORT_FIELDS[1:-1])


def export_used(screen, output):
    """One row per direct Atlas library, derived exclusively from the merged ledger."""
    used = {}
    with screen.open(newline="", encoding="utf-8") as stream:
        for row in csv.DictReader(stream):
            if row["library_plans"] not in USED:
                continue
            record = {field: row[field] for field in EXPORT_FIELDS}
            key = row["repository"].strip().casefold()
            if (repo_key(row["source_url"]) != key or not row["library_ids"]
                    or row["recorded_license"].casefold() in {"", "unknown", "none", "noassertion"}
                    or not row["version_pin"] or not re.fullmatch("(?:[0-9a-f]{40}|[0-9a-f]{64})", row["commit"])
                    or row["pinned_source"] != row["source_url"] + "/tree/" + row["commit"]):
                raise ValueError(f"Incomplete adopted source metadata: {key}")
            record["repository"] = key
            if used.setdefault(key, record) != record:
                raise ValueError(f"Conflicting adopted source metadata: {key}")
    with output.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=EXPORT_FIELDS, lineterminator="\n")
        writer.writeheader()
        writer.writerows(used[k] for k in sorted(used))
    return len(used)


def main():
    out = FOLDER / "screen-merged.csv"
    original = out.read_bytes() if out.exists() else None
    rows = collect(FOLDER)
    retain_reviews(rows, out)
    libraries = tomllib.loads((ROOT / "census/libraries.toml").read_text())["library"]
    mapping = admissions(ROOT, libraries)
    manifest = ROOT / "lake-manifest.json"
    revisions = {repo_key(pkg["url"]): pkg["rev"] for pkg in
                 (json.loads(manifest.read_text())["packages"] if manifest.exists() else [])
                 if pkg.get("type") == "git"}
    sources = {}
    for lib in libraries:
        key = repo_key(lib["repo"])
        if not key and lib["plan"] not in USED:
            continue
        if not key or key in sources:
            raise ValueError(f"Invalid or duplicate source: {lib['repo']}")
        sources[key] = lib
    found = len(rows)
    for key, lib in sources.items():
        if key not in rows and lib["plan"] in USED:
            rows[key].append(dict(repository=key, discipline="supplement", decision="existing-source",
                                  reason="Atlas source outside the current search", evidence="census/libraries.toml"))
    with tempfile.TemporaryDirectory(dir=FOLDER) as temp:
        pending = Path(temp) / out.name
        with pending.open("w", newline="", encoding="utf-8") as f:
            writer = csv.DictWriter(f, fieldnames=FIELDS + EXTRA, lineterminator="\n")
            writer.writeheader()
            for key in sorted(rows):
                lib = sources.get(key, {})
                entry = mapping[key]
                plan = lib.get("plan", "")
                state = ("indexed" if entry["theories"] else "vendored-unmapped" if plan == "vendored"
                         else "registered-only" if lib else "no-library-match")
                url = lib.get("repo", "https://github.com/" + rows[key][0]["repository"]).rstrip("/")
                commit = revisions.get(key, "") if plan == "require" else lib.get("commit", "")
                notices = []
                if plan == "vendored":
                    folder = ROOT / "vendor" / lib["id"]
                    notices = sorted(p.relative_to(ROOT).as_posix() for p in folder.iterdir()
                                     if p.is_file() and p.name.upper().startswith(("LICENSE", "NOTICE", "COPYING", "PORTING")))
                for row in rows[key]:
                    writer.writerow(dict(row, origin="supplement" if row["discipline"] == "supplement" else "search",
                                         source_url=url, recorded_license=lib.get("license", ""),
                                         version_pin=lib.get("pin", ""), commit=commit,
                                         pinned_source=f"{url}/tree/{commit}" if commit else "",
                                         local_attribution="; ".join(notices), atlas_import=state,
                                         library_ids=lib.get("id", ""), library_plans=plan,
                                         theory_ids=" ".join(sorted(entry["theories"])),
                                         proposition_ids=" ".join(sorted(entry["propositions"]))))
        export = Path(temp) / "used-libraries.csv"
        count = export_used(pending, export)
        if (out.read_bytes() if out.exists() else None) != original:
            raise ValueError("Screen changed during generation. Retry with the latest reviews.")
        pending.replace(out)
        export.replace(FOLDER / export.name)
    print(f"{found} search hits, {len(rows)-found} supplemental sources, {count} libraries in use")
    print(dict(sorted(Counter(r["decision"] for group in rows.values() for r in group).items())))


if __name__ == "__main__":
    main()
