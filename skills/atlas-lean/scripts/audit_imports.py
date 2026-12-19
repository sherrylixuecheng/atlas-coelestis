"""Read-only Atlas import triage. Print JSON, never run Lean or edit source."""

from collections import Counter, defaultdict
import json
import re
import tomllib

from verify_module import ROOT, TREES, strip_comments

IMPORT = re.compile(r"(?m)^[ \t]*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.']+)")
DECL = re.compile(
    r"(?m)^[ \t]*(?:@\[[^\]]*\]\s*)?(?:(?:protected|noncomputable|public|unsafe)\s+)*"
    r"(theorem|lemma|def|structure|class|inductive|abbrev)\s+([\w.']+)"
)


def reachable(graph, roots):
    seen, todo = set(), list(roots)
    while todo:
        node = todo.pop()
        if node not in seen:
            seen.add(node)
            todo.extend(graph.get(node, ()))
    return seen


def scan(root):
    graph, symbols, words, lines = {}, {}, {}, {}
    reverse, owners = defaultdict(set), defaultdict(set)
    report = {key: [] for key in ("duplicate", "missing", "statement_boundary",
                                  "alternate_path", "no_name_hit", "indirect_use", "split_review")}
    for catalog in sorted((root / "catalog").glob("[0-9]*.toml")):
        for entry in tomllib.loads(catalog.read_text()).get("theory", []):
            for name in entry.get("draft_modules", []):
                owners["Coelestis." + name].add(entry["id"])
    trees = (*TREES, "CoelestisImports")
    for tree in trees:
        paths = sorted((root / tree).rglob("*.lean"))
        entrypoint = root / (tree + ".lean")
        if entrypoint.is_file():
            paths.append(entrypoint)
        for path in paths:
            name = ".".join(path.relative_to(root).with_suffix("").parts)
            raw = path.read_text()
            code = re.sub(r'"(?:\\.|[^"\\\n])*"', '""', strip_comments(raw))
            imports = IMPORT.findall(code)
            graph[name] = set(imports)
            lines[name] = len(raw.splitlines())
            symbols[name] = DECL.findall(code)
            words[name] = set(re.findall(r"[\w']+", IMPORT.sub("", code)))
            for dep, count in Counter(imports).items():
                reverse[dep].add(name)
                if count > 1:
                    report["duplicate"].append([name, dep, count])

    for caller, deps in sorted(graph.items()):
        for dep in sorted(deps):
            if dep not in graph:
                if dep.startswith(tuple(t + "." for t in trees)):
                    report["missing"].append([caller, dep])
                continue
            if caller.startswith("CoelestisStatements.") and dep.startswith("Coelestis."):
                proof = any(k in ("lemma", "theorem") for k, _ in symbols[dep])
                report["statement_boundary"].append([caller, dep, proof])
            if caller in trees:  # Root files intentionally aggregate the whole tree.
                continue
            via = sorted(d for d in deps - {dep} if dep in reachable(graph, [d]))
            if via:
                report["alternate_path"].append([caller, dep, via])
            if not (caller.startswith("Coelestis.") and dep.startswith("Coelestis.")):
                continue
            tokens = {s.split(".")[-1] for _, s in symbols[dep]}
            consumers = reachable(reverse, [caller]) - {caller}
            users = sorted(c for c in consumers if tokens & words[c])
            if tokens and not tokens & words[caller]:
                report["no_name_hit"].append([caller, dep, users])
                lost = reachable(graph, [dep]) - reachable(graph, deps - {dep})
                for provider in sorted(lost - {dep}):
                    hits = words[caller] & {s.split(".")[-1] for _, s in symbols.get(provider, ())}
                    if hits:
                        report["indirect_use"].append(
                            [caller, dep, provider, sorted(hits)]
                        )
            elif tokens and not users and owners[caller] & owners[dep]:
                own_test = dep.replace("Coelestis.", "CoelestisTest.", 1)
                if reverse[dep] - {own_test, *trees} == {caller}:
                    report["split_review"].append(
                        [lines[caller] + lines[dep], caller, dep, sorted(owners[caller] & owners[dep])]
                    )
    report["split_review"].sort()
    report["files"] = dict(Counter(m.split(".")[0] for m in graph))
    return dict(report)


if __name__ == "__main__":
    print(json.dumps(scan(ROOT), ensure_ascii=False, indent=2))
