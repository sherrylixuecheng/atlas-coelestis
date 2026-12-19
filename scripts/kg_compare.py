#!/usr/bin/env python3
"""Compare curated science relations and compiled references at one Git revision."""
import argparse
import csv
import json
import math
import random
from collections import Counter, defaultdict, deque
from itertools import combinations, product
from pathlib import Path

from kg_export import load_snapshot, resolve_revision

RELATIONS = ("depends", "generalizes", "approximates", "equivalent")
OVERLAP_METRICS = ("pairs", "shared", "congrArg_only", "without_congrArg",
                   "at_most_10pct", "at_most_5pct", "at_most_1pct")
UNKNOWN = "unknown or ambiguous"


def source_label(proposition):
    source = proposition.get("source", "")
    if ":" in source:
        return source.split(":", 1)[0]
    if not source and proposition["lean"].startswith("Coelestis."):
        return "Atlas Coelestis"
    return UNKNOWN


def index_roots(theories, proof, *, strict=False):
    """Count each constant once. Keep catalogue ownership separate from discovery links."""
    aliases, crosslisted = defaultdict(list), defaultdict(set)
    excluded, expected = Counter(), {}
    for tid, theory in theories.items():
        for pid in theory.get("crosslist", []):
            crosslisted[pid].add(tid)
        for prop in theory.get("propositions", []):
            if prop.get("retired") or prop.get("kind") == "statement":
                continue
            pid, name = prop["id"], prop["lean"].removeprefix("_root_.")
            if pid in expected:
                raise ValueError(f"Duplicate proposition ID {pid}")
            expected[pid] = name
            aliases[name].append((tid, pid, source_label(prop)))

    compiled = proof["propositionRoots"]
    if strict and (expected != compiled or crosslisted.keys() - expected.keys()):
        raise ValueError("Catalogue and proof snapshot disagree. Choose a reconciled --rev.")
    roots = {}
    for name, records in sorted(aliases.items()):
        node = proof["nodes"].get(name)
        valid = []
        for tid, pid, source in records:
            if pid not in compiled:
                excluded["no_compiled_root"] += 1
            elif compiled[pid] != name:
                excluded["name_mismatch"] += 1
            elif node is None:
                excluded["missing_node"] += 1
            elif node.get("kind", None if strict else "theorem") != "theorem":
                excluded["invalid_root_kind"] += 1
            elif node.get("truncated", strict):
                excluded["truncated_root"] += 1
            elif "roots" in proof and name not in proof["roots"].get(tid, []):
                excluded["missing_theory_root"] += 1
            else:
                valid.append((tid, pid, source))
        if not valid:
            continue
        # A missing alias must not make a historically shared root look unique.
        parents = {tid for tid, _, _ in records}
        ids = {pid for _, pid, _ in valid}
        sources = {src for _, _, src in valid}
        roots[name] = {
            "parents": sorted(parents), "propositions": sorted(ids),
            "crosslisted_in": sorted({tid for pid in ids for tid in crosslisted.get(pid, ())}),
            "source": next(iter(sources)) if len(sources) == 1 else UNKNOWN,
            "deps": set(node["deps"]),
        }
    if strict and excluded:
        raise ValueError(f"Incomplete or invalid proof roots: {dict(excluded)}")
    return roots, dict(sorted(excluded.items()))


def source_group(left, right):
    if UNKNOWN in (left, right):
        return "unknown"
    return "same_source" if left == right else "different_sources"


def catalogue_edges(theories):
    """Use the recorded A relation B order, with bidirectional equivalence."""
    relations = defaultdict(set)
    adjacency = defaultdict(set)
    for left, theory in theories.items():
        for kind in RELATIONS:
            for right in theory.get(kind, []):
                if right not in theories or left == right:
                    continue
                relations[left, right].add(kind)
                if kind == "equivalent":
                    relations[right, left].add(kind)
                adjacency[left].add(right)
                adjacency[right].add(left)
    return relations, adjacency


def distances(start, adjacency):
    result = {start: 0}
    queue = deque([start])
    while queue:
        left = queue.popleft()
        for right in adjacency.get(left, ()):
            if right not in result:
                result[right] = result[left] + 1
                queue.append(right)
    return result


def field_relation(left, right):
    if not left or not right:
        return "unknown"
    return "overlapping" if left & right else "disjoint"


def pair_status(pair, observed, curated):
    if pair in observed:
        if pair in curated:
            return "both"
        if pair[::-1] in curated:
            return "reverse_curated_only"
        return "missing_curated_candidate"
    if pair[::-1] in observed:
        return "reverse_call_only"
    return "curated_only"


def call_crosswalk(roots, parents, theories, fields, curated, adjacency):
    by_theory = Counter()
    matrix = Counter()
    all_calls = []
    source_calls = defaultdict(Counter)
    for left, root in roots.items():
        for right in sorted((root["deps"] & roots.keys()) - {left}):
            a, b = parents.get(left), parents.get(right)
            source = source_group(root["source"], roots[right]["source"])
            if a is None or b is None:
                scope, field = "ambiguous_parent", "unknown"
            else:
                i, j = theories[a]["dir"], theories[b]["dir"]
                matrix[i, j] += 1
                field = field_relation(fields[i], fields[j])
                if a == b:
                    scope = "within_theory"
                else:
                    scope = "same_direction" if i == j else "cross_direction"
                    by_theory[a, b] += 1
            for group in ("all", source):
                source_calls[group][scope] += 1
                source_calls[group]["total"] += 1
                source_calls[group]["disjoint_fields"] += field == "disjoint"
                if a and b:
                    source_calls[group]["both"] += (a, b) in curated
            all_calls.append((left, right, "|".join(root["propositions"]),
                              "|".join(roots[right]["propositions"]),
                              a or "", b or "", scope, field, source))
    observed = set(by_theory)
    rows = []
    cache = {}
    for a, b in sorted(observed | curated.keys()):
        if a not in cache:
            cache[a] = distances(a, adjacency)
        rows.append((a, b, by_theory[a, b], by_theory[b, a],
                     "|".join(sorted(curated.get((a, b), ()))),
                     "|".join(sorted(curated.get((b, a), ()))),
                     pair_status((a, b), observed, curated),
                     cache[a].get(b, "disconnected")))
    return all_calls, observed, rows, matrix, source_calls


def proposition_crosswalk(theories, roots, calls):
    # One declaration sometimes has several proposition IDs. Collapse editorial
    # references at that level while keeping each original record auditable.
    ids = {prop: lean for lean, root in roots.items() for prop in root["propositions"]}
    curated = defaultdict(set)
    unmapped = 0
    collapsed = 0
    for theory in theories.values():
        for prop in theory.get("propositions", []):
            a = prop["id"]
            for b in prop.get("depends", []):
                if a not in ids or b not in ids:
                    unmapped += 1
                elif ids[a] == ids[b]:
                    collapsed += 1
                else:
                    curated[ids[a], ids[b]].add(f"{a}>{b}")
    observed = {(row[0], row[1]) for row in calls}
    rows = [(a, b, int((a, b) in observed), int((b, a) in observed),
             "|".join(sorted(curated.get((a, b), ()))),
             "|".join(sorted(curated.get((b, a), ()))),
             pair_status((a, b), observed, curated))
            for a, b in sorted(observed | curated.keys())]
    return rows, unmapped, collapsed


def source_controls(calls, roots, parents, curated):
    def counts(filtered):
        observed = {(row[4], row[5]) for row in filtered if row[4] and row[5] and row[4] != row[5]}
        return len(filtered), len(observed), len(observed & curated.keys())

    yield ("all", "", *counts(calls), len(curated))
    # A curated theory pair without a call has no declaration-source stratum.
    for group in ("same_source", "different_sources", "unknown"):
        yield ("source_stratum", group, *counts([row for row in calls if row[8] == group]), "")
    for source in sorted({root["source"] for root in roots.values()} - {UNKNOWN}):
        retained = {name for name, root in roots.items() if root["source"] != source}
        mapped = {parent for name, parent in parents.items() if name in retained}
        filtered = [row for row in calls if row[0] in retained and row[1] in retained]
        yield ("leave_one_source_out", source, *counts(filtered),
               sum(mapped.issuperset(edge) for edge in curated))


def swap_edges(edges, positions, rng, attempts):
    """Make directed two-edge switches, retaining degree sequences and simplicity."""
    accepted = 0
    if len(edges) < 2:
        return accepted
    for _ in range(attempts):
        i, j = rng.sample(range(len(edges)), 2)
        a, b = edges[i]
        c, d = edges[j]
        if a == c or b == d or a == d or c == b:
            continue
        first, second = (a, d), (c, b)
        if first in positions or second in positions:
            continue
        positions.remove(edges[i])
        positions.remove(edges[j])
        edges[i], edges[j] = first, second
        positions.update((first, second))
        accepted += 1
    return accepted


def degree_null(observed, curated, theories, fields, seed, draws):
    def scores(pairs):
        return (
            len(pairs & curated.keys()),
            sum(theories[a]["dir"] != theories[b]["dir"] for a, b in pairs),
            sum(field_relation(fields[theories[a]["dir"]], fields[theories[b]["dir"]])
                == "disjoint" for a, b in pairs),
        )

    rng = random.Random(seed)
    edges = sorted(observed)
    positions = set(edges)
    burn_in = 20 * len(edges)
    between_draws = 10 * len(edges)
    accepted = swap_edges(edges, positions, rng, burn_in)
    samples = []
    for _ in range(draws):
        accepted += swap_edges(edges, positions, rng, between_draws)
        samples.append(scores(positions))
    names = ("directed_editorial_overlap", "cross_direction_pairs", "disjoint_field_pairs")
    metrics = {}
    for name, actual, values in zip(names, scores(observed), zip(*samples)):
        metrics[name] = {
            "observed": actual, "mean": sum(values) / draws,
            "min": min(values), "max": max(values),
            "upper_tail_fraction": (1 + sum(value >= actual for value in values)) / (draws + 1),
            "lower_tail_fraction": (1 + sum(value <= actual for value in values)) / (draws + 1),
        }
    return {"seed": seed, "draws": draws, "accepted_swaps": accepted,
            "attempted_swaps": burn_in + draws * between_draws, "metrics": metrics, "samples": samples}


def helper_overlap(roots, parents, theories, fields):
    frequencies = Counter(dep for root in roots.values() for dep in root["deps"])
    thresholds = tuple(math.floor(fraction * len(roots)) for fraction in (0.10, 0.05, 0.01))
    field_groups = defaultdict(list)
    for name, parent in parents.items():
        field = fields[theories[parent]["dir"]]
        if field:
            field_groups[field].append(roots[name])
    buckets = defaultdict(Counter)
    for (left_fields, left), (right_fields, right) in combinations(field_groups.items(), 2):
        if left_fields & right_fields:
            continue
        for a, b in product(left, right):
            shared = a["deps"] & b["deps"]
            smallest = min((frequencies[d] for d in shared if d != "congrArg"), default=math.inf)
            flags = (True, bool(shared), shared == {"congrArg"}, smallest < math.inf,
                     *(smallest <= cutoff for cutoff in thresholds))
            source_pair = tuple(sorted((a["source"], b["source"])))
            buckets[source_pair].update(metric for metric, keep in zip(OVERLAP_METRICS, flags) if keep)
    all_counts = Counter()
    strata = defaultdict(Counter)
    lost = defaultdict(Counter)
    for pair, counts in buckets.items():
        all_counts.update(counts)
        strata[source_group(*pair)].update(counts)
        for source in set(pair) - {UNKNOWN}:
            lost[source].update(counts)
    sources = sorted({root["source"] for root in roots.values()} - {UNKNOWN})
    rows = [("all", "", all_counts)]
    rows.extend(("source_stratum", group, strata[group])
                for group in ("same_source", "different_sources", "unknown"))
    rows.extend(("leave_one_source_out", source, all_counts - lost[source]) for source in sources)
    return rows, thresholds, frequencies


def blinded_review(rows, theories, seed):
    strata = defaultdict(list)
    seen = set()
    # Prefer the observed call orientation when a pair occurs in both orders.
    for a, b, _, _, _, _, status, _ in sorted(rows, key=lambda row: (-row[2], row[:2])):
        unordered = tuple(sorted((a, b)))
        if unordered in seen:
            continue
        seen.add(unordered)
        strata[status].append((a, b))
    rng = random.Random(seed)
    selected = []
    for status, pairs in sorted(strata.items()):
        selected.extend((a, b, status) for a, b in rng.sample(pairs, min(30, len(pairs))))
    rng.shuffle(selected)
    blinded, key = [], []
    for index, (a, b, status) in enumerate(selected, 1):
        identifier = f"R{index:03d}"
        left, right = (a, b) if rng.randrange(2) else (b, a)
        blinded.append((identifier, left, theories[left]["name"],
                        right, theories[right]["name"], "", "", ""))
        key.append((identifier, a, b, status))
    return blinded, key


def write_csv(directory, name, columns, rows):
    with (directory / name).open("w", encoding="utf-8", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(columns)
        writer.writerows(rows)


def compare(sky, proof, directory, revision, seed, draws):
    theories = {theory["id"]: theory for theory in sky["theories"]}
    fields = {d["n"]: frozenset(d.get("fields", [])) for d in sky["directions"]}
    roots, excluded = index_roots(theories, proof)
    parents = {name: root["parents"][0] for name, root in roots.items() if len(root["parents"]) == 1}
    mapped_theories = set(parents.values())
    catalogue, adjacency = catalogue_edges(theories)
    curated = {edge: kinds for edge, kinds in catalogue.items() if mapped_theories.issuperset(edge)}
    calls, observed, theory_rows, matrix, source_calls = call_crosswalk(
        roots, parents, theories, fields, curated, adjacency)
    prop_rows, unmapped_prop, collapsed_prop = proposition_crosswalk(theories, roots, calls)
    overlap_rows, thresholds, frequencies = helper_overlap(roots, parents, theories, fields)
    null = degree_null(observed, curated, theories, fields, seed, draws)
    blinded, key = blinded_review(theory_rows, theories, seed)
    directory.mkdir(parents=True, exist_ok=True)
    write_csv(directory, "roots.csv", ("declaration", "propositions", "parents", "compiled_module",
                                      "source_group", "parent_attribution", "direct_refs", "crosslisted_in"),
              ((name, "|".join(r["propositions"]), "|".join(r["parents"]),
                proof["nodes"][name].get("module", ""), r["source"],
                "unique" if name in parents else "ambiguous", len(r["deps"]), "|".join(r["crosslisted_in"]))
               for name, r in roots.items()))
    write_csv(directory, "direct-calls.csv",
              ("caller", "callee", "caller_propositions", "callee_propositions",
               "caller_parent", "callee_parent", "scope", "field_relation", "source_stratum"), calls)
    write_csv(directory, "direction-matrix.csv", ("caller_direction", *sorted(fields)),
              ((i, *(matrix[i, j] for j in sorted(fields))) for i in sorted(fields)))
    write_csv(directory, "theory-crosswalk.csv",
              ("caller_parent", "callee_parent", "calls", "reverse_calls", "curated_relations",
               "reverse_curated_relations", "status", "catalogue_distance"), theory_rows)
    write_csv(directory, "proposition-crosswalk.csv",
              ("caller", "callee", "call", "reverse_call", "curated_propositions",
               "reverse_curated_propositions", "status"), prop_rows)
    write_csv(directory, "theory-source-controls.csv",
              ("control", "source", "direct_references", "directed_cross_theory_pairs",
               "pairs_with_directed_curated_relation", "mapped_curated_theory_pairs"),
              source_controls(calls, roots, parents, curated))
    write_csv(directory, "disjoint-field-overlap.csv", ("control", "source", *OVERLAP_METRICS),
              ((control, source, *(counts[metric] for metric in OVERLAP_METRICS))
               for control, source, counts in overlap_rows))
    write_csv(directory, "helper-frequencies.csv", ("declaration", "root_frequency"),
              sorted(frequencies.items(), key=lambda entry: (-entry[1], entry[0])))
    write_csv(directory, "null-draws.csv", tuple(null["metrics"]), null.pop("samples"))
    write_csv(directory, "review-blinded.csv",
              ("review_id", "theory_a", "name_a", "theory_b", "name_b", "scientific_relation",
               "direction", "evidence_and_reasoning"), blinded)
    write_csv(directory, "review-key.csv", ("review_id", "theory_a", "theory_b", "stratum"), key)
    unordered_distances = {tuple(sorted(row[:2])): row[7] for row in theory_rows if row[2]}
    distance_counts = Counter("disconnected" if d == "disconnected" else
                              "3_or_more" if d >= 3 else str(d) for d in unordered_distances.values())
    summary = {
        "revision": revision, "toolchain": proof.get("version"),
        "matched_proposition_records": sum(len(root["propositions"]) for root in roots.values()),
        "crosslisted_declarations": sum(bool(r["crosslisted_in"]) for r in roots.values()),
        "matched_declarations": len(roots), "excluded_proposition_records": excluded,
        "ambiguous_parent_declarations": len(roots) - len(parents), "mapped_theories": len(mapped_theories),
        "theories": len(theories),
        "direct_declaration_calls": len(calls), "calls_by_source_stratum": source_calls,
        "curated_theory_pairs": len(catalogue), "mapped_curated_theory_pairs": len(curated),
        "directed_cross_theory_call_pairs": len(observed),
        "unordered_cross_theory_call_pairs": len(unordered_distances),
        "unordered_cross_theory_catalogue_distance": distance_counts,
        "theory_crosswalk_status": Counter(row[6] for row in theory_rows),
        "proposition_crosswalk_status": Counter(row[6] for row in prop_rows),
        "unmapped_proposition_dependencies": unmapped_prop, "same_declaration_dependencies": collapsed_prop,
        "helper_frequency_ceilings": dict(zip(OVERLAP_METRICS[-3:], thresholds)),
        "disjoint_field_overlap": overlap_rows[0][2], "degree_preserving_null": null,
        "review_candidates": len(blinded),
    }
    (directory / "summary.json").write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rev", default="HEAD")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--seed", type=int, default=20261216)
    parser.add_argument("--draws", type=int, default=199)
    args = parser.parse_args()
    if args.draws < 1:
        parser.error("--draws must be positive")
    revision = resolve_revision(args.rev)
    sky, proof = load_snapshot(revision)
    summary = compare(sky, proof, args.out, revision, args.seed, args.draws)
    print(f"{revision[:12]}: {summary['matched_declarations']} declarations, "
          f"{summary['direct_declaration_calls']} direct references")


if __name__ == "__main__":
    main()
