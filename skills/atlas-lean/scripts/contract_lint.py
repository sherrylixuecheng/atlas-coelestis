"""Static comparator-contract lint for a Coelestis/ module and its CoelestisStatements twin.

Heuristic text parsing; it never starts Lean. Findings:
  [a] a def/abbrev/instance only in the proof file that precedes a contract definition
      (Lean may reuse its `_proof_N` auxiliary lemmas inside the later contract definition);
  [b] a contract definition, or a contract theorem's statement, that names a theorem or lemma
      whose proof is `sorry` in the Statements file (its proof becomes part of the contract);
  [c] a `private` declaration in both twins used by a contract definition or statement
      (`_private.<module>` names never match between the trees);
  [d] an anonymous `instance` (also `local`/`scoped`, with or without a priority) before a
      declaration present in both files. Lean names it from its type; when the type names nothing
      from this module or package, it appends `_coelestis` or `_coelestisStatements`, so the name
      differs between the trees (MK-15). A counter suffix can also differ. Name every instance.
A contract definition is a def/abbrev/instance/structure/class/inductive declared in both files.
Theorems listed in the `lean` of a catalogue entry whose `module` is this module are compared by
statement only, so [b] skips them. Exit 1 when there are findings.
"""

import argparse
import os
from pathlib import Path
import re
import sys
import tomllib

DEF_KINDS = {"def", "abbrev", "instance", "structure", "class", "inductive", "irreducible_def", "opaque"}
THM_KINDS = {"theorem", "lemma"}
MODS = r"(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|nonrec|public)\s+)*"
DECL = re.compile(
    r"^" + MODS + r"(class\s+inductive|theorem|lemma|def|abbrev|instance|structure|class|inductive"
    r"|irreducible_def|opaque)\b(.*)$"
)
# Column-0 commands that end the previous declaration.
COMMAND = re.compile(
    r"^(?:@\[|private\b|protected\b|noncomputable\b|partial\b|unsafe\b|nonrec\b|public\b|theorem\b"
    r"|lemma\b|def\b|abbrev\b|instance\b|structure\b|class\b|inductive\b|irreducible_def\b|opaque\b"
    r"|namespace\b|end\b|section\b|open\b|variable\b|set_option\b|universe\b|attribute\b|#|example\b"
    r"|notation\b|local\b|scoped\b|macro\b|macro_rules\b|syntax\b|alias\b|export\b|mutual\b"
    r"|elab\b|deriving\b|omit\b|include\b|import\b)"
)
IDENT = re.compile(r"[\w'.!?]+")
INSTANCE = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|local|scoped)\s+)*"
                      r"instance\b(?:\s*\(priority\s*:=[^)]*\))?(.*)$")


def strip_comments(src):
    """Blank out nested comments and string contents, keeping line boundaries."""
    out, depth, i = [], 0, 0
    while i < len(src):
        if src.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and src.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            out.append("\n" if src[i] == "\n" else " ")
            i += 1
        elif src.startswith("--", i):
            j = src.find("\n", i)
            i = len(src) if j < 0 else j
        elif src[i] == '"':
            j = i + 1
            while j < len(src) and src[j] not in '"\n':
                j += 2 if src[j] == "\\" else 1
            out.append('""')
            i = j + 1
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def parse(src):
    """Return declarations in order: dicts with kind, name (full), private, line, head, body."""
    lines = strip_comments(src).splitlines()
    stack, decls, cur = [], [], None

    def close():
        if cur is not None:
            cur["body"] = "\n".join(cur.pop("lines"))
            decls.append(cur)

    for n, line in enumerate(lines, 1):
        t = line.strip()
        column0 = line[:1] not in ("", " ", "\t")
        if cur is not None and column0 and COMMAND.match(line):
            close()
            cur = None
        m = DECL.match(t) if column0 or cur is None else None
        if m:
            kind, rest = m.group(1).split()[0], m.group(2)
            rest = re.sub(r"^\s*\(priority\s*:=[^)]*\)", "", rest)
            nm = re.match(r"\s*([^\s:(\[{⦃]+)", rest) if kind != "instance" or re.match(r"\s*[^\s:(\[{⦃]", rest) else None
            if nm and nm.group(1) not in ("where", ":="):
                short = nm.group(1)
            else:
                short = "instance@" + " ".join(rest.split(":=")[0].split())
            full = short.removeprefix("_root_.") if short.startswith("_root_.") else ".".join(filter(None, [*stack, short]))
            cur = {"kind": kind, "name": full, "private": bool(re.match(r"(?:@\[[^\]]*\]\s*)*(?:\w+\s+)*?private\b", t)),
                   "line": n, "lines": [line]}
            continue
        if column0 and t.startswith("namespace "):
            stack.append(t.split()[1])
        elif column0 and re.match(r"(?:noncomputable\s+)?section\b", t):
            stack.append("")
        elif column0 and re.match(r"end\b", t):
            if stack:
                stack.pop()
        elif cur is not None:
            cur["lines"].append(line)
    close()
    for d in decls:
        body = d["body"]
        cut = re.search(r":=|\bwhere\b|^\s*\|", body, re.M)
        d["head"] = body[: cut.start()] if cut else body
        d["sorry"] = re.search(r"\bsorry\b", body) is not None
    return decls


def anonymous_instances(src, decls):
    """(line, head, names a local declaration) for each anonymous instance at column 0."""
    lines = strip_comments(src).splitlines()
    local = {d["name"].rsplit(".", 1)[-1] for d in decls if not d["name"].rsplit(".", 1)[-1].startswith("instance@")}
    found = []
    for n, line in enumerate(lines, 1):
        m = INSTANCE.match(line)
        if not m or re.match(r"\s*[^\s:(\[{⦃]", m.group(1)) and not re.match(r"\s*where\b", m.group(1)):
            continue
        head = [m.group(1)]
        for nxt in lines[n:]:
            if nxt[:1] not in ("", " ", "\t") or re.search(r":=|\bwhere\b", head[-1]):
                break
            head.append(nxt)
        head = re.split(r":=|\bwhere\b", " ".join(" ".join(head).split()))[0].strip()
        toks = {p for tok in IDENT.findall(head) for p in tok.split(".")}
        found.append((n, head, bool(toks & local)))
    return found


def mentions(text, names):
    """Names from `names` (full names) that `text` refers to, by full name or dotted suffix."""
    by_last = {}
    for full in names:
        by_last.setdefault(full.rsplit(".", 1)[-1], []).append(full)
    found = set()
    for tok in IDENT.findall(text):
        parts = tok.strip(".").split(".")
        for k in range(1, len(parts) + 1):
            cand = ".".join(parts[:k])
            for full in by_last.get(parts[k - 1], ()):
                if full == cand or full.endswith("." + cand):
                    found.add(full)
    return found


def lint_text(proof_src, stmt_src, targets=(), path="Coelestis/?.lean"):
    proof, stmt = parse(proof_src), parse(stmt_src)
    pnames = {d["name"] for d in proof}
    snames = {d["name"] for d in stmt}
    shared = pnames & snames
    findings = []
    # [a] proof-only definitions before a later contract definition, in proof-file order.
    contract_lines = [(d["line"], d["name"]) for d in proof if d["kind"] in DEF_KINDS and d["name"] in shared]
    for d in proof:
        if d["kind"] in {"def", "abbrev", "instance", "irreducible_def", "opaque"} and d["name"] not in snames:
            later = [nm for ln, nm in contract_lines if ln > d["line"]]
            if later:
                findings.append((path, d["line"], "a",
                                 f"proof-only {d['kind']} {d['name']} precedes contract definition {later[0]}"
                                 + (f" (+{len(later) - 1} more)" if len(later) > 1 else "")))
    # Contract texts on the statement side: shared definition bodies and shared theorem statements.
    sorry_thms = {d["name"] for d in stmt if d["kind"] in THM_KINDS and d["sorry"]} - set(targets)
    privates = {d["name"] for d in stmt if d["private"]} & {d["name"] for d in proof if d["private"]}
    spath = path.replace("Coelestis/", "CoelestisStatements/", 1)
    for d in stmt:
        if d["name"] not in shared:
            continue
        if d["kind"] in DEF_KINDS:
            what, text = f"contract {d['kind']} {d['name']}", d["body"]
        elif d["kind"] in THM_KINDS:
            what, text = f"statement of {d['name']}", d["head"]
        else:
            continue
        for name in sorted(mentions(text, sorry_thms - {d["name"]})):
            findings.append((spath, d["line"], "b", f"{what} uses {name}, which is sorry in Statements"))
        for name in sorted(mentions(text, privates - {d["name"]})):
            findings.append((spath, d["line"], "c", f"{what} uses private {name} (present in both trees)"))
    # [d] anonymous instances that precede a declaration present in both files.
    insts = {}
    for side, decls, src, p in (("proof", proof, proof_src, path), ("stmt", stmt, stmt_src, spath)):
        last = max((d["line"] for d in decls if d["name"] in shared), default=0)
        insts[side] = [(ln, head, loc, p) for ln, head, loc in anonymous_instances(src, decls) if ln < last]
    stmt_heads = [head for _, head, _, _ in insts["stmt"]]
    proof_heads = [head for _, head, _, _ in insts["proof"]]
    for side, other in (("proof", stmt_heads), ("stmt", proof_heads)):
        for ln, head, loc, p in insts[side]:
            if side == "stmt" and head in proof_heads:
                continue  # reported once, on the proof file
            twin = "also in Statements" if side == "proof" and head in other else (
                "proof file only" if side == "proof" else "Statements file only")
            risk = "type names a local declaration" if loc else "type names nothing local: per-tree name suffix"
            findings.append((p, ln, "d", f"anonymous instance `{head}` before a contract declaration ({twin}; {risk})"))
    return findings


_TARGETS_CACHE = {}


def catalogue_targets(root, module):
    """`lean` names of catalogue entries whose `module` is `module`.

    The catalogue is parsed once per process into a module -> names index; the index is rebuilt
    only when a catalogue file is added, removed or changed (path, mtime and size)."""
    files = sorted((root / "catalog").glob("[0-9][0-9]_*.toml"))
    stamp = tuple((str(f), st.st_mtime_ns, st.st_size) for f in files for st in (f.stat(),))
    key = str(root)
    cached = _TARGETS_CACHE.get(key)
    if cached is None or cached[0] != stamp:
        index = {}
        for f in files:
            for t in tomllib.loads(f.read_text()).get("theory", []):
                mod = t.get("module")
                if isinstance(mod, str):
                    index.setdefault(mod, set()).update(n.removeprefix("_root_.") for n in t.get("lean", []))
        cached = _TARGETS_CACHE[key] = (stamp, index)
    return set(cached[1].get(module, ()))


def lint_module(root, rel):
    rel = rel.removesuffix(".lean").removeprefix("Coelestis/")
    proof, stmt = root / "Coelestis" / f"{rel}.lean", root / "CoelestisStatements" / f"{rel}.lean"
    if not proof.is_file() or not stmt.is_file():
        return None
    module = rel.replace("/", ".")
    targets = catalogue_targets(root, module)
    return lint_text(proof.read_text(), stmt.read_text(), targets, f"Coelestis/{rel}.lean")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("modules", nargs="*", help="Dir/File or Coelestis/Dir/File.lean")
    parser.add_argument("--all", action="store_true", help="every Coelestis/ module with a Statements twin")
    args = parser.parse_args(argv)
    root = Path(os.environ.get("ATLAS_ROOT") or Path.cwd()).resolve()
    rels = list(args.modules)
    if args.all:
        rels += [str(p.relative_to(root / "Coelestis").with_suffix(""))
                 for p in sorted((root / "Coelestis").rglob("*.lean"))
                 if (root / "CoelestisStatements" / p.relative_to(root / "Coelestis")).is_file()]
    if not rels:
        parser.error("give a module or --all")
    count = 0
    for rel in rels:
        found = lint_module(root, rel)
        if found is None:
            if not args.all:
                print(f"skip · {rel}: no proof/Statements pair", file=sys.stderr)
            continue
        for path, line, code, msg in found:
            print(f"{path}:{line}: [{code}] {msg}")
        count += len(found)
    return 1 if count else 0


if __name__ == "__main__":
    sys.exit(main())
