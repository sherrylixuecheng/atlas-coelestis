#!/usr/bin/env python3
"""Check catalogue ID continuity and documented curation migrations.

    python3 scripts/check_proposition_history.py [--base HEAD] [--head REV]

Without --head, inspect the working tree. CI supplies the PR base or push-before
SHA and --head HEAD. An all-zero push-before SHA means an empty initial snapshot.
Only these snapshots are read; no Lean build or history traversal is required.

Historical theories without `propositions` reserve no inferred/ordinal IDs. Their
first explicit mappings establish identity. Thereafter an ID retains its parent,
Lean declaration, optional upstream source and exact source file. Adding or
removing an explicit `file` also changes identity: the history check cannot prove
that a previously implicit source resolves to the same file. Names, reviews and
prerequisites may change; list order does not matter.
Retire a mapping with {id="QM-02.1", retired=true, note="reason"};
keep the tombstone unless an explicit curation migration releases the number.
A curation migration may `repoint` a local proposition to another declaration
when only the declaration name changes (same statement, e.g. a wrapper removed).
After freeze, neither renumbering nor reuse is allowed.
When a whole theory is merged away, its entry moves to catalog/retired/theories.toml
with tombstones for its propositions.
"""
import argparse
from dataclasses import dataclass, replace
from pathlib import Path
import re
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parent.parent
POLICY = "catalog/retired/numbering.toml"
CATALOG_PATH = re.compile(r"catalog/([0-9][0-9]_[^/]+|retired/theories)\.toml")


@dataclass(frozen=True)
class Proposition:
    parent: str
    lean: str | None
    source: str | None
    file: str | None
    kind: str
    retired: bool
    location: str

    @property
    def identity(self):
        return self.parent, self.lean, self.source, self.file


def git(root, *args):
    result = subprocess.run(["git", *args], cwd=root, capture_output=True, text=True,
                            encoding="utf-8")
    if result.returncode:
        raise ValueError(f"git {' '.join(args)}: {result.stderr.strip()}")
    return result.stdout


def catalogue_files(root, revision):
    if revision is None:
        return [(str(p.relative_to(root)), p.read_text(encoding="utf-8"))
                for p in sorted((root / "catalog").glob("[0-9][0-9]_*.toml"))
                + sorted((root / "catalog").glob("retired/theories.toml"))
                + list(root.glob(POLICY))]
    if re.fullmatch(r"0{40}|0{64}", revision):
        return []
    # Resolve before constructing `REV:path`, including refs containing punctuation.
    tree = git(root, "rev-parse", "--verify", "--end-of-options", f"{revision}^{{tree}}").strip()
    paths = git(root, "ls-tree", "-r", "--name-only", "-z", tree, "--", "catalog").split("\0")
    return [(p, git(root, "show", f"{tree}:{p}"))
            for p in sorted(paths) if p == POLICY or CATALOG_PATH.fullmatch(p)]


def snapshot(files, label):
    propositions, errors = {}, []
    for path, contents in files:
        try:
            catalogue = tomllib.loads(contents)
        except tomllib.TOMLDecodeError as exc:
            errors.append(f"{label}:{path}: invalid TOML: {exc}")
            continue
        theories = catalogue.get("theory", [])
        if not isinstance(theories, list):
            errors.append(f"{label}:{path}: theory must be a list")
            continue
        for theory in theories:
            if not isinstance(theory, dict) or not isinstance(theory.get("id"), str):
                errors.append(f"{label}:{path}: theory needs a string id")
                continue
            parent = theory["id"]
            mappings = theory.get("propositions", [])
            if not isinstance(mappings, list):
                errors.append(f"{label}:{path}:{parent}: propositions must be a list")
                continue
            for prop in mappings:
                location = f"{path}:{parent}"
                if not isinstance(prop, dict) or not isinstance(prop.get("id"), str):
                    errors.append(f"{label}:{location}: proposition needs a string id")
                    continue
                pid = prop["id"]
                if not re.fullmatch(re.escape(parent) + r"\.[1-9][0-9]*", pid):
                    errors.append(f"{label}:{location}: invalid proposition id {pid!r}")
                    continue
                retired = prop.get("retired") is True
                if retired:
                    if (set(prop) != {"id", "retired", "note"}
                            or not isinstance(prop.get("note"), str) or not prop["note"].strip()):
                        errors.append(f"{label}:{location}:{pid}: tombstone needs only id, retired=true and a nonempty note")
                        continue
                elif (not isinstance(prop.get("lean"), str) or not prop["lean"].strip()
                      or any(key in prop and (not isinstance(prop[key], str) or not prop[key].strip())
                             for key in ("source", "file"))):
                    errors.append(f"{label}:{location}:{pid}: active proposition needs a Lean declaration and, if present, nonempty source and file strings")
                    continue
                if pid in propositions:
                    errors.append(f"{label}:{location}: duplicate proposition id {pid}")
                    continue
                propositions[pid] = Proposition(parent, prop.get("lean"), prop.get("source"),
                                                 prop.get("file"), prop.get("kind", "theorem"), retired, location)
    return propositions, errors


def numbering(files):
    """A missing policy in legacy revisions permits no exceptions by itself."""
    data = tomllib.loads(dict(files).get(POLICY, ""))
    stage, log = data.get("stage"), data.get("migration", [])
    if POLICY in dict(files) and stage not in ("curation", "frozen"):
        raise ValueError(f"{POLICY}: expected stage curation or frozen")
    if data.keys() - {"stage", "migration"} or not isinstance(log, list):
        raise ValueError(f"{POLICY}: invalid numbering policy")
    return stage, log


def theory_index(files):
    return {t["id"]: (path == "catalog/retired/theories.toml", t.get("name"))
            for path, text in files if path != POLICY
            for t in tomllib.loads(text).get("theory", [])}


def migrate(before, after, base, current):
    """Apply each migration to the comparison baseline only."""
    old_stage, history = numbering(before)
    stage, log = numbering(after)
    if (old_stage and not stage) or (old_stage == "frozen" and stage != "frozen"):
        raise ValueError("numbering policy removed or freeze reversed")
    if log[:len(history)] != history:
        raise ValueError("numbering migration history is append-only")
    if not before:  # initial push has no previous snapshot
        return base
    previous, present = theory_index(before), theory_index(after)
    moved_theories, released, repointed = set(), set(), set()
    for record in log[len(history):]:
        if old_stage == "frozen" or stage != "curation":
            raise ValueError("numbering is frozen")
        if (not isinstance(record, dict) or record.keys() - {"reason", "moves", "reuse", "drop", "repoint"}
                or not isinstance(record.get("reason"), str) or not record["reason"].strip()):
            raise ValueError("each migration needs a reason")
        moves, reuse = record.get("moves", {}), record.get("reuse", [])
        drop, repoint = record.get("drop", []), record.get("repoint", {})
        if (not isinstance(moves, dict) or not isinstance(reuse, list) or not isinstance(drop, list)
                or not isinstance(repoint, dict)
                or not (moves or reuse or drop or repoint)
                or not all(isinstance(x, str) for x in [*moves.values(), *reuse, *drop])
                or len(set(reuse)) != len(reuse) or len(set(drop)) != len(drop)):
            raise ValueError("invalid migration moves, reuse, drop or repoint")
        occupied = {prop.lean for prop in base.values() if not prop.retired} if repoint else set()
        for pid, lean in repoint.items():  # same ID and statement, new local declaration name
            prop = base.get(pid)
            if prop is None or prop.retired or prop.source is not None:
                raise ValueError(f"{pid}: repoint requires an active local proposition")
            if not isinstance(lean, str) or not lean.strip() or lean == prop.lean:
                raise ValueError(f"{pid}: repoint requires a new declaration name")
            if lean in occupied:
                raise ValueError(f"{pid}: repoint target {lean!r} already belongs to another ID")
            if pid in moves or prop.parent in moves or pid in drop or prop.parent in drop:
                raise ValueError(f"{pid}: repoint must preserve the ID and parent in this batch")
            occupied.add(lean)
            repointed.add(lean)
            base[pid] = replace(prop, lean=lean)
        for key in drop:  # delete outright, tombstones included; the ID becomes free
            if "." in key and key not in previous:  # a proposition (theory IDs may also be dotted)
                if key not in base:
                    raise ValueError(f"{key}: drop requires an existing ID")
                del base[key]
            else:
                if key not in previous:
                    raise ValueError(f"{key}: drop requires an existing ID")
                del previous[key]
                for pid in [pid for pid, prop in base.items() if prop.parent == key]:
                    del base[pid]
        released.update(reuse)
        for key in reuse:
            if key in base and base[key].retired:
                del base[key]
            elif key in previous and previous[key][0]:
                del previous[key]
            else:
                raise ValueError(f"{key}: reuse requires a retired ID")
        for src, dst in moves.items():
            if src == dst or (src not in previous and src not in base):
                raise ValueError(f"{src}: unknown or unchanged migration source")
            if ("." in src) != ("." in dst):
                raise ValueError(f"{src}: cannot exchange theory and proposition IDs")
        renamed = {}
        for tid, item in previous.items():
            target = moves.get(tid, tid)
            if target in renamed or (tid in moves and item[0]):
                raise ValueError(f"{tid}: invalid or occupied theory destination {target}")
            renamed[target] = item
        moved_theories = {moves.get(k, k) for k in moved_theories | (moves.keys() & previous.keys())}
        previous = renamed
        remapped = {}
        for pid, prop in base.items():
            parent = moves.get(prop.parent, prop.parent)
            target = moves.get(pid, parent + "." + pid.rsplit(".", 1)[1])
            if target in remapped or (pid in moves and prop.retired):
                raise ValueError(f"{pid}: invalid or occupied proposition destination {target}")
            remapped[target] = replace(prop, parent=target.rpartition(".")[0])
        base = remapped
    if repointed:
        seen = set()
        for pid, prop in current.items():
            if prop.retired or prop.lean not in repointed:
                continue
            if prop.lean in seen:
                raise ValueError(f"{pid}: repoint target {prop.lean!r} also belongs to another ID")
            seen.add(prop.lean)
    for key in released:
        if "." in key:
            if key not in current or current[key].retired:
                raise ValueError(f"{key}: released proposition must have an active replacement")
        elif key not in present or present[key][0]:
            raise ValueError(f"{key}: released theory must have an active replacement")
    for tid, (retired, name) in previous.items():
        if tid not in present:
            raise ValueError(f"{tid}: ID deleted; retain a retirement record or document a migration")
        if tid in moved_theories and present[tid] != (False, name):
            raise ValueError(f"{tid}: migrate the existing theory before editing its name")
        if retired and not present[tid][0]:
            raise ValueError(f"{tid}: retired theory ID reused")
    return base


def compare(base, current):
    errors = []
    previous_ids = {prop.identity: pid for pid, prop in base.items() if not prop.retired}
    for pid, old in sorted(base.items()):
        new = current.get(pid)
        if new is None:
            errors.append(f"{old.location}:{pid}: ID deleted; retain {{id=\"{pid}\", retired=true, note=\"reason\"}} in its parent theory")
        elif old.parent != new.parent:
            errors.append(f"{new.location}:{pid}: parent changed from {old.parent}; IDs cannot be reassigned")
        elif old.retired and not new.retired:
            errors.append(f"{new.location}:{pid}: retired ID reused; assign a fresh ID")
        elif not old.retired and not new.retired and old.kind != new.kind:
            errors.append(f"{new.location}:{pid}: declaration kind changed; retire the old ID and assign a fresh ID")
        elif not old.retired and not new.retired and old.file != new.file:
            errors.append(f"{new.location}:{pid}: source file changed from {old.file!r} to {new.file!r}; adding, removing or changing file changes permanent identity; retire the old ID and assign a fresh ID")
        elif not old.retired and not new.retired and old.identity != new.identity:
            errors.append(f"{new.location}:{pid}: declaration/source reassigned from {old.lean!r} ({old.source or 'local'}) to {new.lean!r} ({new.source or 'local'}); retire the old ID and assign a fresh ID")
    for pid, prop in sorted(current.items()):
        previous = previous_ids.get(prop.identity) if not prop.retired else None
        if previous is not None and previous != pid:
            errors.append(f"{prop.location}:{pid}: mapping previously identified as {previous}; retain its original ID instead of renumbering")
    return errors


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--base", default="HEAD", help="base revision (default: HEAD)")
    parser.add_argument("--head", help="current revision (default: working tree)")
    args = parser.parse_args()
    try:
        before = catalogue_files(ROOT, args.base)
        after = catalogue_files(ROOT, args.head)
        base, errors = snapshot(before, args.base)
        current, current_errors = snapshot(after, args.head or "working tree")
    except (ValueError, OSError) as exc:
        print(f"proposition history: {exc}", file=sys.stderr)
        print("Fetch the base revision before checking (CI uses fetch-depth: 0).", file=sys.stderr)
        return 1
    errors += current_errors
    if not errors:
        try:
            errors += compare(migrate(before, after, base.copy(), current), current)
        except ValueError as exc:
            errors.append(str(exc))
    if errors:
        print("proposition history: FAILED", file=sys.stderr)
        for error in errors:
            print(f"  {error}", file=sys.stderr)
        return 1
    print(f"proposition history: ok ({len(base)} base IDs, {len(current)} current IDs; historical unmapped theories reserve no IDs)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
