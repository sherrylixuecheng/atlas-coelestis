"""Read Atlas catalogue and snapshot metadata without loading Lean or writing files."""
import argparse
from collections import defaultdict
import gzip
import io
import json
from pathlib import Path
import subprocess
import tarfile
import tomllib


def git(*args):
    return subprocess.check_output(["git", *args])


def inputs(rev):
    pattern = "catalog/[0-9]*.toml"
    if rev is None:
        return ("worktree", [p.read_bytes() for p in sorted(Path().glob(pattern))],
                Path("site/interior.gz").read_bytes(), Path("lean-toolchain").read_bytes())
    commit = git("rev-parse", "--verify", "--end-of-options", rev + "^{commit}").decode().strip()
    with tarfile.open(fileobj=io.BytesIO(git("archive", commit, pattern))) as arc:
        files = [arc.extractfile(f).read() for f in arc if f.isfile() and Path(f.name).match(pattern)]
    return commit, files, git("show", commit + ":site/interior.gz"), git("show", commit + ":lean-toolchain")


def audit(groups, graph, version, top):
    theories, props, roots, directions = {}, {}, {}, {}
    for group in groups:
        for theory in group["theory"]:
            tid = theory["id"]
            if tid in theories:
                raise ValueError(f"duplicate theory {tid}")
            theories[tid] = theory
            status = theory["status"]
            has_proof = (status == "proved" or status.startswith("imported")
                         or (status == "proved-partial" and "module" in theory))
            for p in theory.get("propositions", []):
                if p.get("retired"):
                    continue
                pid = p["id"]
                if pid in props:
                    raise ValueError(f"duplicate proposition {pid}")
                props[pid] = p
                directions[pid] = group["direction"]
                if has_proof and p.get("kind") != "statement":
                    roots[pid] = p["lean"]
    if not theories:
        raise ValueError("empty catalogue")
    result = dict(theories=len(theories), active_propositions=len(props),
                  proposition_review_fields=sum(bool(p.get("reviewed")) for p in props.values()),
                  expected_theorem_roots=len(roots))
    actual = graph["propositionRoots"]
    issues = dict(missing=sorted(roots.keys() - actual.keys()), extra=sorted(actual.keys() - roots.keys()),
                  changed=sorted(k for k in roots.keys() & actual.keys() if roots[k] != actual[k]),
                  invalid_nodes=sorted(k for k, n in actual.items() if graph["nodes"].get(n, {}).get("kind") != "theorem"),
                  toolchain_mismatch=graph["version"] != version)
    ids = {name: pid for pid, name in roots.items()}
    if len(ids) != len(roots) or any(issues.values()):
        return dict(result, snapshot_issues=issues, ambiguous_names=len(ids) != len(roots))
    edges = {(p, ids[d]) for p, n in roots.items() for d in graph["nodes"][n]["deps"]
             if d in ids and ids[d] != p}
    users = defaultdict(set)
    cross = 0
    for a, b in edges:
        if a.rsplit(".", 1)[0] != b.rsplit(".", 1)[0]:
            users[b].add(a.rsplit(".", 1)[0])
            cross += 1
    ranked = sorted(users, key=lambda k: (-len(users[k]), k))[:top]
    return dict(result, direct_edges=len(edges), cross_theory_edges=cross,
                cross_direction_edges=sum(directions[a] != directions[b] for a, b in edges),
                without_direct_numbered_edge=len(roots) - len({k for pair in edges for k in pair}),
                reused_across_theories=len(users),
                shortlist=[dict(id=k, name=props[k]["name"], lean=roots[k],
                                citing_theories=sorted(users[k])) for k in ranked])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--rev")
    mode.add_argument("--worktree", action="store_true")
    parser.add_argument("--top", type=int, default=10)
    args = parser.parse_args()
    if args.top < 0:
        parser.error("--top must be nonnegative")
    revision, files, packed, toolchain = inputs(args.rev)
    report = audit([tomllib.loads(f.decode()) for f in files], json.loads(gzip.decompress(packed)),
                   toolchain.decode().strip(), args.top)
    print(json.dumps(dict(revision=revision, **report), ensure_ascii=False, indent=2))
    raise SystemExit(2 if "snapshot_issues" in report else 0)
