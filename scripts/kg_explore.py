"""Evidence-linked exploration of a committed Atlas. Never edit the catalogue."""
import argparse
import json
import math
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path

from graph import fully_covered, LINKS
from kg_compare import index_roots
from kg_export import git, load_snapshot, resolve_revision, tree_paths


def learning_order(records, target, known=()):
    """All explicit prerequisites, ancestors first. Mastery stops that branch."""
    done, active, order = set(known), set(), []
    def visit(key):
        if key in active:
            raise ValueError(f"Cycle at {key}")
        if key not in records:
            raise ValueError(f"Missing prerequisite {key}")
        if key in done:
            return
        active.add(key)
        for dep in sorted(records[key].get("depends", [])):
            visit(dep)
        active.remove(key)
        done.add(key)
        order.append(key)
    visit(target)
    return order


def frontier(theories):
    children = defaultdict(set)
    for dest, t in theories.items():
        for source in t.get("depends", []):
            children[source].add(dest)
    rows = []
    for key, t in theories.items():
        if t["status"] != "todo":
            continue
        blockers = [x for x in t.get("depends", []) if not fully_covered(theories[x])]
        reached, todo = set(), [key]
        while todo:
            for child in children[todo.pop()]:
                if child not in reached:
                    reached.add(child)
                    todo.append(child)
        rows.append(dict(id=key, blockers=sorted(blockers), downstream=len(reached),
                         downstream_todo=sum(theories[x]["status"] == "todo" for x in reached)))
    return sorted(rows, key=lambda r: (bool(r["blockers"]), -r["downstream_todo"], -r["downstream"], r["id"]))


def retrieval(theories, proof, cutoff, top):
    """Withhold all catalogue links from features. One best witness per parent pair."""
    names, _ = index_roots(theories, proof, strict=True)
    witnesses = {}
    freq = Counter()
    for name, root in names.items():
        if len(root["parents"]) == 1:
            witnesses[name] = (root["parents"][0], root["propositions"][0])
        freq.update(root["deps"])
    weights = {d: math.log(len(names) / n) for d, n in freq.items()
               if 2 <= n <= cutoff * len(names) and d not in names and proof["nodes"][d]["kind"] == "theorem"}
    # Singletons cannot support overlap but do contribute to the union penalty.
    postings, totals = defaultdict(list), {}
    for name in sorted(witnesses):
        features = sorted({d for d in proof["nodes"][name]["deps"] if d not in names
                           and freq[d] <= cutoff * len(names) and proof["nodes"][d]["kind"] == "theorem"})
        totals[name] = sum(math.log(len(names)/freq[d]) for d in features)
        for d in features:
            if d in weights:
                postings[d].append(name)
    shared = defaultdict(list)
    for d in sorted(postings):
        for a, b in combinations(postings[d], 2):
            if witnesses[a][0] != witnesses[b][0]:
                shared[a, b].append(d)
    best = {}
    for (a, b), helpers in shared.items():
        weight = sum(weights[d] for d in helpers)
        score = weight / (totals[a] + totals[b] - weight)
        (i, x), (j, y) = sorted((witnesses[a], witnesses[b]))
        if (i, j) not in best or score > best[i, j]["score"]:
            best[i, j] = dict(pair=[i, j], propositions=[x, y], score=score,
                              shared=sorted(helpers, key=lambda h: (freq[h], h)))
    observed = {tuple(sorted((i, j))) for i, t in theories.items() for k in LINKS for j in t.get(k, [])}
    ranked = sorted(best.values(), key=lambda r: (-r["score"], r["pair"]))
    mapped = {k for k, _ in witnesses.values()}
    eligible = {pair for pair in observed if set(pair) <= mapped}
    hits = sum(tuple(row["pair"]) in observed for row in ranked[:top])
    tied = sum(r["score"] == ranked[top-1]["score"] for r in ranked) if len(ranked) >= top else 0
    candidates = []
    for row in ranked:
        i, j = row["pair"]
        if (i, j) in observed:
            continue
        row["cross_direction"] = theories[i]["dir"] != theories[j]["dir"]
        row["evidence"] = "shared helper only; relationship unreviewed"
        candidates.append(row)
    return dict(cutoff=cutoff, tied_at_cutoff=tied, scored_pairs=len(best), mapped_parents=len(mapped),
                eligible_pairs=math.comb(len(mapped), 2), catalogue_pairs=len(eligible),
                top_k=min(top, len(ranked)), catalogue_matches=hits,
                candidates_without_catalogue_edge=len(candidates), candidates=candidates[:top])


def boundary_probe(size=6, alpha=0, beta=1):
    """Author calculation for CG-02, not a replay of an upstream proof."""
    if size < 3:
        raise ValueError("Use at least three sites for a simple cycle")
    residuals = {}
    for cyclic in (True, False):
        matrix = [[alpha if i == j else beta if abs(i-j) == 1 or (cyclic and abs(i-j) == size-1)
                   else 0 for j in range(size)] for i in range(size)]
        # H applied to the all-ones vector is its vector of row sums.
        residuals["ring" if cyclic else "chain"] = [sum(row) - (alpha + 2*beta) for row in matrix]
    return dict(size=size, alpha=alpha, beta=beta, residuals=residuals,
                evidence="author calculation; vary the endpoint coupling only")


def explore(sky, proof, target, known, cutoff, top, notes):
    theories = {t["id"]: t for t in sky["theories"]}
    props = {p["id"]: p for t in theories.values() for p in t.get("propositions", []) if not p.get("retired")}
    records = theories if target in theories else props
    if target not in records or not set(known) <= records.keys():
        raise ValueError("Target and known IDs must exist in the same layer")
    order = learning_order(records, target, known)
    study = []
    for key in order:
        item = records[key]
        row = dict(id=key, name=item["name"], depends=item.get("depends", []))
        if key in props:
            note = notes.get(key)
            if note and note["lean"] != item["lean"]:
                raise ValueError(f"Review note mismatch: {key}")
            row.update(lean=item["lean"], source=item.get("url"), assumptions_draft=(note or {}).get("assumptions"),
                       scope_limit_draft=(note or {}).get("gap"), evidence=(note or {}).get("evidence"))
            name = proof["propositionRoots"].get(key)
            if name:
                row["direct_references"] = sorted(proof["nodes"][name]["deps"])
        else:
            row["status"] = item["status"]
            row["propositions"] = [p["id"] for p in item.get("propositions", []) if not p.get("retired")]
        study.append(row)
    result = dict(target=target, known=sorted(set(known)), study=study, frontier=frontier(theories),
                  retrieval=retrieval(theories, proof, cutoff, top))
    if target.split(".")[0] == "CG-02":
        result["boundary_probe"] = [boundary_probe(beta=b) for b in (-1, 0, 1)]
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rev", default="HEAD")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--target", default="NE-02.8")
    parser.add_argument("--known", nargs="*", default=[])
    parser.add_argument("--cutoff", type=float, default=.01)
    parser.add_argument("--top", type=int, default=50)
    args = parser.parse_args()
    if not 0 < args.cutoff < 1 or args.top < 1:
        parser.error("Use 0 < cutoff < 1 and top >= 1")
    rev = resolve_revision(args.rev)
    sky, proof = load_snapshot(rev)
    # Revisions after the notes became local-only have none; the study then omits them.
    notes = {r["id"]: r for path in tree_paths(rev, "docs/proposition-review")
             if Path(path).name.startswith("directions-") and path.endswith(".json")
             for r in json.loads(git("show", f"{rev}:{path}"))}
    result = explore(sky, proof, args.target, args.known, args.cutoff, args.top, notes)
    args.out.mkdir(parents=True, exist_ok=True)
    data = dict(revision=rev, **result)
    # Keep hints and evidence separate so the student can attempt the step first.
    questions = [f"# {args.target} · 学习路径 / Study path", ""]
    for item in result["study"]:
        questions.extend([f"## {item['id']} · {item['name']}", "",
                          "前置 / Prerequisites: " + (", ".join(item["depends"]) or "未登记 / none recorded"), "",
                          "使用了哪些条件？改变一个条件后，哪一步需要重查？",
                          "Which assumptions do you need? Change one and identify the step to recheck.", ""])
    if "boundary_probe" in result:
        questions += ["删去六元环的首尾耦合，均匀向量还是本征向量吗？分别试 β = −1、0、1。",
                      "Remove the closing bond of a six-site ring. Test the uniform vector for β = −1, 0, 1."]
    (args.out / "study.md").write_text("\n".join(questions) + "\n", encoding="utf-8")
    (args.out / "exploration.json").write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n")
    print(len(result["study"]), "study steps,", len(result["frontier"]), "todo entries,",
          result["retrieval"]["scored_pairs"], "scored theory pairs")


if __name__ == "__main__":
    main()
