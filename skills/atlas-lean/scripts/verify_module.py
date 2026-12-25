"""Screen an Atlas proof trio, or one CoelestisShared module. Header comparison is textual, not a comparator verdict."""

import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile
import tomllib

from contract_lint import lint_module

SLOT = Path(__file__).resolve().with_name("lean_slot.sh")
ROOT = Path(os.environ.get("ATLAS_ROOT") or Path.cwd()).resolve()
if not all((ROOT / f).is_file() for f in ("Coelestis.lean", "lean-toolchain")):
    raise SystemExit("Run from the Atlas Coelestis root or set ATLAS_ROOT.")
TREES = ("Coelestis", "CoelestisStatements", "CoelestisTest")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide|implemented_by|axiom|axioms)\b")
HEADER = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\]\s*)?(?:(?:protected|noncomputable|public)\s+)*"
    # Equation-style definitions end their signature at the first pattern.
    # Otherwise the next theorem's := can swallow that theorem's axiom check.
    r"(theorem|lemma|def)\s+([^\s:(\[{]+)(.*?)(?::=|(?=^[ \t]*\|(?![|>])[^\n]*=>))",
    re.S | re.M,
)


def strip_comments(src):
    """Preserve line boundaries and strings while skipping nested Lean comments."""
    out, depth, i = [], 0, 0
    token = re.compile(r'--[^\n]*|"(?:\\.|[^"\\\n])*"|[^/"-]+|.')
    while i < len(src):
        if src.startswith("/-", i):
            depth += 1
            out.append(" ")
            i += 2
        elif depth and src.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            if src[i] == "\n":
                out.append("\n")
            i += 1
        else:
            m = token.match(src, i)
            if not m[0].startswith("--"):
                out.append(m[0])
            i = m.end()
    if depth:
        raise ValueError("unclosed block comment")
    return "".join(out)


def headers(src):
    """Collect ordinary Atlas declarations, retaining namespace and declaration kind."""
    stack, result = [], {}
    matches = {m.start(): m for m in HEADER.finditer(src)}
    offset = 0
    for line in src.splitlines(keepends=True):
        t = line.strip()
        m = matches.get(offset)
        offset += len(line)
        if t.startswith("namespace "):
            stack.append(t.split()[1])
        elif re.match(r"(?:noncomputable )?section\b", t):
            stack.append("")
        elif re.match(r"end\b", t) and stack:
            stack.pop()
        elif m:
            kind, name, signature = m.groups()
            full = ".".join(filter(None, [*stack, name]))
            if full in result:
                raise ValueError(f"duplicate declaration {full}")
            result[full] = (kind, " ".join(signature.split()))
    return result


def upstream_headers(src):
    """Declarations of the Coelestis modules a proof file imports, transitively."""
    imports = re.compile(r"(?m)^[ \t]*import\s+(Coelestis\.\S+)")
    todo, seen, result = imports.findall(src), set(), {}
    while todo:
        module = todo.pop()
        path = ROOT / (module.replace(".", "/") + ".lean")
        if module in seen or not path.is_file():
            continue
        seen.add(module)
        text = strip_comments(path.read_text())
        result.update(headers(text))
        todo += imports.findall(text)
    return result


def test_optional(rel):
    """Assembly, scope-closed and parent modules are tested through their component modules."""
    return re.search(r"(Assembly|ScopeClosed|Parent)", rel.rsplit("/", 1)[-1]) is not None


def sources(rel):
    test = ROOT / "CoelestisTest" / (rel + ".lean")
    return tuple(
        None if tree == "CoelestisTest" and test_optional(rel) and not test.exists()
        else (ROOT / tree / (rel + ".lean")).read_text()
        for tree in TREES
    )


def numbered_declarations(rel):
    """Read active local proposition mappings for this module from the checkout."""
    module = rel.replace("/", ".")
    numbered = set()
    for path in sorted((ROOT / "catalog").glob("[0-9][0-9]_*.toml")):
        for theory in tomllib.loads(path.read_text()).get("theory", []):
            if theory.get("module") != module or theory.get("status") not in {"proved", "stated"}:
                continue
            prefix = re.escape(theory["id"]) + r"\.[1-9]\d*"
            for prop in theory.get("propositions", []):
                name = prop.get("lean")
                if (
                    not prop.get("retired") and "source" not in prop
                    and prop.get("kind", "theorem") == "theorem"
                    and name in theory.get("lean", [])
                    and re.fullmatch(prefix, prop.get("id", ""))
                ):
                    numbered.add(name.removeprefix("_root_."))
    return numbered


def review_public_declarations(proof, stmt, rel):
    numbered = None
    if rel is not None:
        try:
            numbered = numbered_declarations(rel)
        except (OSError, tomllib.TOMLDecodeError) as exc:
            print(f"REVIEW · numbering check unavailable · {exc}")
    for name, (kind, _) in sorted(proof.items()):
        if kind == "def":
            continue
        if name not in stmt:
            if numbered is not None and name in numbered:
                print(f"REVIEW · statement mirror · {name} is numbered but only found in the proof")
            elif kind == "lemma":
                print(f"REVIEW · helper visibility · {name} is proof-only; check downstream use and standalone value")
            else:
                print(f"REVIEW · statement mirror · {name} is only found in the proof")
        if numbered is not None and name not in numbered and (kind == "theorem" or name in stmt):
            print(f"REVIEW · proposition numbering · {name} has no active local proposition ID")


def screen(original, rel=None):
    proof, stmt, test = (None if s is None else strip_comments(s) for s in original)
    for tree, src in zip(TREES, (proof, stmt, test)):
        if src is None:
            print(f"REVIEW · no test file · {tree} is optional for assembly-type modules")
            continue
        if not src.strip():
            raise ValueError(f"{tree} is empty")
        if tree == "CoelestisStatements" and re.search(
            r"(?m)^[ \t]*(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?Coelestis(?:Test)?(?:\.|\s|$)",
            src,
        ):
            raise ValueError("statement imports a proof module")
        code = re.sub(r'"(?:\\.|[^"\\\n])*"', '""', src)
        if tree == "CoelestisTest" and not re.search(r"\b(example|theorem|lemma)\b", code):
            raise ValueError("test has no recognizable example or theorem")
        bad = set(FORBIDDEN.findall(code))
        if tree == "CoelestisStatements":
            bad.discard("sorry")
        if bad:
            raise ValueError(f"{tree} forbidden tokens {sorted(bad)}")
    a, b = headers(proof), headers(stmt)
    review_public_declarations(a, b, rel)
    missing = b.keys() - a.keys()
    if any(b[k][0] == "def" for k in missing):
        # A statement may restate a definition its proof imports, with the same header.
        upstream = upstream_headers(proof)
        inherited = {k for k in missing if b[k][0] == "def" and upstream.get(k) == b[k]}
        for k in sorted(inherited):
            print(f"REVIEW · inherited definition · {k} is declared by an imported proof module")
        missing -= inherited
    differences = {
        "missing from proof": missing,
        "definition only in proof": {k for k in a.keys() - b.keys() if a[k][0] == "def"},
        "changed header": {k for k in a.keys() & b.keys() if a[k] != b[k]},
    }
    if any(differences.values()):
        raise ValueError(
            "\n".join(f"{msg}: {sorted(keys)}" for msg, keys in differences.items() if keys)
        )
    names = [n for n, (kind, _) in a.items() if kind != "def"]
    if not names:
        if not a:
            raise ValueError("no public theorem or lemma recognized")
        # Definitions only: the headers above already match the statement.
        if test is None:
            raise ValueError("definitions-only module has no test file")
        print(f"Definitions-only module: no theorem to compare · {len(a)} definitions match the statement")
        return names
    print(f"Static screen OK · {len(a)} headers · {len(names)} theorems/lemmas", flush=True)
    print("Declarations:", ", ".join(names), flush=True)
    return names


def screen_shared(original):
    """A CoelestisShared module has no statement or test twin: forbidden tokens only."""
    src = strip_comments(original)
    code = re.sub(r'"(?:\\.|[^"\\\n])*"', '""', src)
    if not code.strip():
        raise ValueError("CoelestisShared module is empty")
    bad = set(FORBIDDEN.findall(code))
    if bad:
        raise ValueError(f"CoelestisShared forbidden tokens {sorted(bad)}")
    decls = headers(src)
    if not decls:
        raise ValueError("no public theorem, lemma or definition recognized")
    names = [n for n, (kind, _) in decls.items() if kind != "def"]
    print(f"Static screen OK · CoelestisShared · {len(decls)} headers · {len(names)} theorems/lemmas", flush=True)
    if names:
        print("Declarations:", ", ".join(names), flush=True)
    return names


def verify(modules, names, original, reread):
    subprocess.run([SLOT, "build", *modules], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory() as tmp:
        probe = Path(tmp) / "Axioms.lean"
        probe.write_text(
            f"import {modules[0]}\n" + "".join(f"#print axioms _root_.{n}\n" for n in names)
        )
        r = subprocess.run([SLOT, "lean", probe], cwd=ROOT, capture_output=True, text=True)
    out = r.stdout + r.stderr
    if r.returncode:
        raise ValueError(f"Lean exited {r.returncode}: {out[:1200]}")
    for name in names:
        matches = re.findall(
            r"'"
            + re.escape(name)
            + r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
            out,
        )
        if len(matches) != 1:
            raise ValueError(f"{name}: missing or ambiguous axiom output")
        extra = {s.strip() for s in matches[0].split(",") if s.strip()} - ALLOWED
        if extra:
            raise ValueError(f"{name}: unexpected axioms {sorted(extra)}")
    if reread() != original:
        raise ValueError("sources changed during verification, discard this result")
    print(f"PASS · targeted builds and {len(names)} axiom checks only")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--static", action="store_true", help="read files only, never start Lean")
    parser.add_argument("--shared", action="store_true",
                        help="one CoelestisShared module (implied by a CoelestisShared/ path)")
    parser.add_argument("module", help="Dir/File, or [Dir/]File with --shared")
    args = parser.parse_args()
    rel = args.module.removesuffix(".lean")
    shared = args.shared or rel.startswith("CoelestisShared/")
    rel = rel.removeprefix("CoelestisShared/" if shared else "Coelestis/")
    if not re.fullmatch(r"[\w']+(?:/[\w']+)" + ("*" if shared else "+"), rel):
        parser.error("expected [Dir/]File" if shared else "expected Dir/File")
    try:
        if shared:
            path = ROOT / "CoelestisShared" / (rel + ".lean")
            reread = path.read_text
            original = reread()
            names = screen_shared(original)
            modules = ["CoelestisShared." + rel.replace("/", ".")]
        else:
            reread = lambda: sources(rel)
            original = reread()
            names = screen(original, rel)
            modules = [tree + "." + rel.replace("/", ".")
                       for tree, src in zip(TREES, original) if src is not None]
            try:
                for path, line, code, msg in lint_module(ROOT, rel) or ():
                    print(f"REVIEW · comparator contract [{code}] · {path}:{line}: {msg}")
            except (OSError, ValueError, tomllib.TOMLDecodeError) as exc:
                print(f"REVIEW · contract lint unavailable · {exc}")
        if args.static:
            print("Unbuilt by this check · axioms and comparator unchecked")
        else:
            verify(modules, names, original, reread)
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        raise SystemExit(f"FAIL · {exc}")
