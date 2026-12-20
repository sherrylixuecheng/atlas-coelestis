"""One repeatable survey command. No Git writes, admission, Lean builds or scheduling."""
import argparse
import csv
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from zipfile import ZipFile

from source_search import TERMS
from sweep import ROOT

HERE = Path(__file__).resolve().parent
BASE = ROOT / "build/github-sweep"
RUNS = BASE / "runs"
INPUTS = ("lean.json", "lean-coverage.json", "supplement", "code", "metadata", "trees")


def step(folder, script, *args):
    subprocess.run([sys.executable, str(HERE / script), *args], check=True,
                   env={**os.environ, "ATLAS_SURVEY_DIR": str(folder)})


def validate(folder):
    # Never publish a partial source search as a new baseline.
    for term in TERMS:
        for page in range(1, 11):
            path = folder / "code" / f"{term}-{page}.json"
            record = json.loads(path.read_text())
            if record["term"] != term:
                raise ValueError(f"Unexpected search term in {path}")
            if page * 100 >= record["reported"]:
                break
    for label in ("lean", "supplement/readmes"):
        if not json.loads((folder / (label + "-coverage.json")).read_text()):
            raise ValueError(f"Empty {label} coverage")


def changes(previous, current):
    def read(folder):
        with (folder / "screen.csv").open() as f:
            return {r["repository"].lower(): r for r in csv.DictReader(f)}
    old, new = read(previous), read(current)
    with (current / "changes.csv").open("w", newline="") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(["repository", "field", "previous", "current"])
        for key in sorted(old.keys() | new.keys()):
            if key not in old or key not in new:
                out.writerow([key, "in screen", key in old, key in new])
                continue
            for field in ("atlas", "domains", "latest release", "default commit", "GitHub license"):
                if old[key][field] != new[key][field]:
                    out.writerow([key, field, old[key][field], new[key][field]])


def finish(folder, previous):
    validate(folder)
    step(folder, "physical.py")
    step(folder, "report.py")
    changes(previous, folder)
    archive = folder / "atlas-github-survey.zip"
    with ZipFile(archive, "a") as z:
        # Keep locally curated declaration notes out of the shareable archive.
        z.write(folder / "changes.csv", "changes.csv")
        if z.testzip() is not None:
            raise ValueError("Invalid survey archive")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--refresh", action="store_true", help="Offline, use latest completed inputs")
    mode.add_argument("--full", action="store_true", help="New public scan, resume on same UTC day")
    args = parser.parse_args()
    RUNS.mkdir(parents=True, exist_ok=True)
    marker = RUNS / "latest"
    previous = RUNS / marker.read_text().strip() if marker.exists() else BASE
    if args.refresh:
        # Symlinks only in a disposable directory. Never write to cached inputs.
        with tempfile.TemporaryDirectory(dir=RUNS) as temp:
            folder = Path(temp)
            for name in INPUTS:
                (folder / name).symlink_to(previous / name)
            finish(folder, previous)
            target = BASE / "refreshed"
            target.mkdir(exist_ok=True)
            for p in folder.iterdir():
                if not p.is_symlink():
                    p.replace(target / p.name)
            print(target)
        return
    now = datetime.now(timezone.utc)
    folder = RUNS / now.date().isoformat()
    if folder == previous:
        print("Today's scan is complete. Use --refresh for local catalogue changes.")
        return
    folder.mkdir(exist_ok=True)
    cutoff = folder / "until"
    if not cutoff.exists():
        cutoff.write_text(now.strftime("%Y-%m-%dT%H:%M:%SZ"))
    for flags in [(), ("--readmes",)]:
        step(folder, "sweep.py", "--until", cutoff.read_text(), *flags)
    for script in ["reconcile.py", "source_search.py", "probe.py", "screen.py", "release_files.py"]:
        step(folder, script)
    finish(folder, previous if (previous / "screen.csv").exists() else folder)
    temp = marker.with_suffix(".tmp")
    temp.write_text(folder.name)
    temp.replace(marker)
    print(folder)


if __name__ == "__main__":
    main()
