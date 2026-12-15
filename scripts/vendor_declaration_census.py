"""Statically inventory named declarations in vendor Lean sources.

    python3 scripts/vendor_declaration_census.py --out /tmp/vendor-declarations.json

This is a source scan, not Lean elaboration: multiline declaration headers,
generated names, macros, and namespace constructs hidden in syntax are outside
its guarantees. Use the output as a review queue, not a proof or completeness
claim about the compiled environment.
"""
import argparse
from collections import Counter, defaultdict
import csv
import json
from pathlib import Path
import re
import subprocess

import check_catalog as catalog

ROOT = catalog.ROOT
DECL = re.compile(r"^\s*(?:(?:@\[[^\]]*\]\s*)+)?(?:(?:public|private|protected|nonrec|unsafe|partial|noncomputable) +)*(theorem|lemma|def)\s+([\w'.]+)")
NAMESPACE = re.compile(r"^\s*namespace\s+([\w'.]+)\s*(?:--.*)?$")
END = re.compile(r"^\s*end(?:\s+([\w'.]+))?\s*(?:--.*)?$")
SECTION = re.compile(r"^\s*(?:noncomputable\s+)?section(?:\s+([\w'.]+))?\s*(?:--.*)?$")


def uncomment(lines):
    """Remove Lean line and nested block comments, preserving line numbers."""
    depth = 0
    for line in lines:
        if not depth and not any(token in line for token in ("/-", "--", '"')):
            yield line
            continue
        result, index, quoted = [], 0, False
        while index < len(line):
            if depth:
                if line.startswith("/-", index):
                    depth += 1
                    index += 2
                elif line.startswith("-/", index):
                    depth -= 1
                    index += 2
                else:
                    index += 1
                continue
            if quoted:
                result.append(line[index])
                if line[index] == "\\" and index + 1 < len(line):
                    result.append(line[index + 1])
                    index += 2
                    continue
                if line[index] == '"':
                    quoted = False
                index += 1
            elif line.startswith("--", index):
                break
            elif line.startswith("/-", index):
                depth = 1
                index += 2
            else:
                if line[index] == '"':
                    quoted = True
                result.append(line[index])
                index += 1
        yield "".join(result)


def scan_file(path, library, text=None):
    """Yield declaration records using a conservative line-oriented scope scan."""
    filename = path.relative_to(ROOT) if path.is_relative_to(ROOT) else path
    namespace = []
    scopes = []
    if text is None:
        text = path.read_text(errors="replace")
    lines = uncomment(text.splitlines())
    for line_no, line in enumerate(lines, 1):
        if match := NAMESPACE.match(line):
            parts = [part for part in match[1].split(".") if part]
            namespace.extend(parts)
            scopes.extend(("namespace", part) for part in parts)
            continue
        if match := SECTION.match(line):
            scopes.append(("section", match[1]))
            continue
        if match := END.match(line):
            ending_parts = match[1].split(".") if match[1] else []
            ending = ending_parts[0] if ending_parts else None
            while scopes:
                kind, label = scopes.pop()
                if kind == "namespace" and namespace:
                    namespace.pop()
                if ending is None or label == ending:
                    break
            continue
        if match := DECL.match(line):
            raw_name = match[2]
            qualified = (raw_name.removeprefix("_root_.") if raw_name.startswith("_root_.")
                         else ".".join((*namespace, raw_name)))
            yield {"library": library, "file": filename.as_posix(),
                   "line": line_no, "kind": match[1], "name": qualified,
                   "private": "private" in line[:match.start(1)].split()}


def catalog_mappings():
    """Index active proposition mappings by resolved vendor file and Lean name."""
    sources = catalog.imported_libraries()
    registry = catalog.Registry(catalog.formalchem_registry())
    registry.folder = ROOT / "vendor" / "FormalChem"
    mappings = defaultdict(list)
    for file, data in catalog.load():
        for theory in data.get("theory", []):
            for prop in theory.get("propositions", []):
                if not isinstance(prop, dict) or prop.get("retired"):
                    continue
                source = prop.get("source")
                if not isinstance(source, str):
                    continue
                library, separator, entry = source.partition(":")
                if not separator or not (ROOT / "vendor" / library).is_dir():
                    continue
                entry = entry.partition("#")[0]
                path = catalog.proposition_source_file(sources, registry, library, entry,
                                                       prop.get("file"))
                if path is None or not path.is_relative_to(ROOT / "vendor"):
                    continue
                row = {"id": prop.get("id"), "theory": theory.get("id"),
                       "catalog": file.relative_to(ROOT).as_posix(), "name": prop.get("lean"),
                       "kind": prop.get("kind", "theorem"), "source": source}
                mappings[(path.relative_to(ROOT).as_posix(), prop.get("lean"))].append(row)
    return mappings


def linked_files(entries, sources, registry):
    """Expand catalogue sources even when a theory has no numbered propositions."""
    linked = set()
    for src in entries:
        repo, entry = src.partition("#")[0].split(":", 1)
        if repo == "FormalChem":
            path = registry.folder / registry[entry]
            linked.update(path.rglob("*.lean") if path.is_dir() else [path])
        else:
            folders = sources.get(repo, [])
            for module in catalog.modules_under(folders, entry):
                path = catalog.proposition_source_file(sources, registry, repo, module)
                if path:
                    linked.add(path)
    return linked


def write_unlinked_modules(output, rows):
    registry = catalog.Registry(catalog.formalchem_registry())
    registry.folder = ROOT / "vendor" / "FormalChem"
    entries = {src for _, data in catalog.load() for t in data.get("theory", [])
               for src in t.get("from", [])}
    linked = linked_files(entries, catalog.imported_libraries(), registry)
    counts = defaultdict(Counter)
    for row in rows:
        if not row.get("private"):
            counts[row["file"]][row["kind"]] += 1
    output.parent.mkdir(parents=True, exist_ok=True)
    with output.open("w", encoding="utf-8", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t")
        writer.writerow(["library", "file", "theorems", "lemmas", "definitions"])
        for path in sorted((ROOT / "vendor").rglob("*.lean")):
            if path not in linked:
                file = path.relative_to(ROOT).as_posix()
                c = counts[file]
                writer.writerow([path.relative_to(ROOT / "vendor").parts[0], file,
                                 c["theorem"], c["lemma"], c["def"]])


def declarations():
    for path in sorted((ROOT / "vendor").rglob("*.lean")):
        relative = path.relative_to(ROOT / "vendor")
        if not relative.parts:
            continue
        library = relative.parts[0]
        yield from scan_file(path, library)


def reconcile():
    mappings = catalog_mappings()
    rows = list(declarations())
    locations = Counter((r["file"], r["name"]) for r in rows)
    parents = defaultdict(set)
    for (file, _), records in mappings.items():
        parents[file].update(r["theory"] for r in records)
    for row in rows:
        key = row["file"], row["name"]
        options = mappings.get(key, [])
        row["catalog"] = options
        if not options:
            row["status"] = "unregistered"
            if row["file"] in parents:
                row["same_file_theories"] = sorted(parents[row["file"]])
        elif len(options) != 1 or locations[key] != 1 or (
                (row["kind"] == "def") != (options[0]["kind"] == "statement")):
            row["status"] = "ambiguous"
        else:
            row["status"] = "registered"
    unmatched = [{"file": file, "status": "unmatched_catalog", **mapping}
                 for (file, name), records in mappings.items() if not locations[file, name]
                 for mapping in records]
    return rows, unmatched


def mark_additions(rows, base):
    """Compare tracked source files only. A move to another file counts as a new location."""
    def git(*args):
        return subprocess.check_output(["git", *args], cwd=ROOT).decode(errors="replace")

    rev = git("rev-parse", "--verify", "--end-of-options", base + "^{commit}").strip()
    changes = git("diff", "--no-renames", "--diff-filter=AM", "--name-status", "-z",
                  rev, "--", "vendor/*.lean").split("\0")
    previous = {}
    for status, file in zip(changes[::2], changes[1::2]):
        text = git("show", f"{rev}:{file}") if status == "M" else ""
        previous[file] = {(r["kind"], r["name"]) for r in
                          scan_file(ROOT / file, Path(file).parts[1], text)}
    for row in rows:
        old = previous.get(row["file"])
        if old is not None and (row["kind"], row["name"]) not in old:
            row["added"] = True


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True,
                        help="write the JSON inventory to this user-selected path")
    parser.add_argument("--base", help="flag declarations added in tracked files since a Git revision")
    parser.add_argument("--queue", type=Path, help="write same-file theorem and lemma candidates as TSV")
    parser.add_argument("--unlinked", type=Path, help="write vendor modules outside catalogue sources as TSV")
    args = parser.parse_args(argv)
    rows, unmatched = reconcile()
    if args.base:
        mark_additions(rows, args.base)
        print("Added declarations by status:", dict(Counter(r["status"] for r in rows if r.get("added"))))
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps({"declarations": rows, "unmatched_catalog": unmatched},
                                   ensure_ascii=False, indent=2) + "\n")
    if args.unlinked:
        write_unlinked_modules(args.unlinked, rows)
    if args.queue:
        args.queue.parent.mkdir(parents=True, exist_ok=True)
        with args.queue.open("w", encoding="utf-8", newline="") as stream:
            writer = csv.writer(stream, delimiter="\t")
            writer.writerow(["library", "same_file_theories", "kind", "name", "file", "line", "added"])
            for row in rows:
                if row.get("same_file_theories") and row["kind"] != "def" and not row.get("private"):
                    writer.writerow([row["library"], ",".join(row["same_file_theories"]),
                                     row["kind"], row["name"], row["file"], row["line"],
                                     "yes" if row.get("added") else ""])
    totals = Counter(row["status"] for row in rows)
    by_library = defaultdict(Counter)
    for row in rows:
        by_library[row["library"]][row["status"]] += 1
    print(f"{len(rows)} declarations; {dict(totals)}; "
          f"{len(unmatched)} catalog propositions unmatched; output: {args.out}")
    for library in sorted(by_library):
        counts = by_library[library]
        print(f"{library}: {sum(counts.values())} declarations; "
              f"registered={counts['registered']}, unregistered={counts['unregistered']}, "
              f"ambiguous={counts['ambiguous']}")
    print("Static line scan only; not an elaborated Lean declaration census.")


if __name__ == "__main__":
    main()
