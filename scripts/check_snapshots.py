#!/usr/bin/env python3
"""Validate generated proof and lesson snapshots without compiling Lean."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def lesson_notes():
    source = (ROOT / "site/js/anatomia.js").read_text(encoding="utf-8")
    payload = source.split("const notes = ", 1)[1].split(";\n", 1)[0]
    return json.loads(payload)


def check_anatomia():
    path = ROOT / "site/anatomia.json"
    data = json.loads(path.read_text(encoding="utf-8"))
    version = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    if data.get("version") != version:
        raise SystemExit("site/anatomia.json is stale: toolchain version differs")
    notes = lesson_notes()
    entries = data.get("entries")
    if set(entries or ()) != set(notes):
        raise SystemExit("site/anatomia.json is stale: lesson IDs differ from anatomia.js")
    for lesson, expected in notes.items():
        actual = entries[lesson]
        source = ROOT / actual.get("source", "")
        if not source.is_file():
            raise SystemExit(f"site/anatomia.json is stale: missing source for {lesson}")
        proofs = actual.get("proofs", {})
        if set(proofs) != set(expected):
            raise SystemExit(f"site/anatomia.json is stale: proof names differ for {lesson}")
        for name, steps in expected.items():
            actual_steps = proofs[name]
            if len(actual_steps) != len(steps) or any(
                not isinstance(step, dict) or not step.get("tactic")
                for step in actual_steps
            ):
                raise SystemExit(f"site/anatomia.json is stale: proof steps differ for {lesson} {name}")


def main():
    check_anatomia()
    print("generated snapshots: ok")


if __name__ == "__main__":
    main()
