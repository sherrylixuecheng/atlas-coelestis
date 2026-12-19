#!/usr/bin/env python3
"""Optional, pinned-environment Leiden sensitivity analysis."""
import argparse
import itertools
import json
from pathlib import Path
import statistics
import sys

import igraph as ig
import leidenalg

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'scripts'))
from kg_export import load_snapshot, resolve_revision
from kg_structure import RELATIONS, analyze

SEEDS = list(range(10))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--rev', default='HEAD')
    parser.add_argument('--out', required=True)
    args = parser.parse_args()
    rev = resolve_revision(args.rev)
    sky, _ = load_snapshot(rev)
    theories = {t['id']: t for t in sky['theories']}
    edges = set()
    for node, theory in theories.items():
        for relation in RELATIONS:
            for target in theory.get(relation) or []:
                if target in theories and target != node:
                    edges.add(tuple(sorted((node, target))))
    active = sorted({v for edge in edges for v in edge})
    isolates = sorted(set(theories) - set(active))
    ids = {v: i for i, v in enumerate(active)}
    graph = ig.Graph(n=len(active), edges=[(ids[a], ids[b]) for a, b in sorted(edges)], directed=False)
    # Assert that this independently constructed projection matches the shared analysis.
    baseline = analyze(sky)
    assert graph.ecount() == baseline['edges_undirected'] and len(isolates) == baseline['isolates']
    assert all(graph.degree(ids[v]) == baseline['metrics'][v]['degree'] for v in active)
    direction = [theories[v]['dir'] for v in active]
    runs, memberships = [], []
    for seed in SEEDS:
        if active:
            partition = leidenalg.find_partition(graph, leidenalg.ModularityVertexPartition,
                                                  n_iterations=-1, seed=seed)
            membership = list(partition.membership)
            modularity = partition.modularity
            direction_nmi = ig.compare_communities(membership, direction, method='nmi')
        else:
            membership, modularity, direction_nmi = [], None, None
        memberships.append(membership)
        runs.append({'seed': seed, 'modularity': modularity,
                     'direction_nmi': direction_nmi,
                     'communities': len(set(membership)),
                     'membership': dict(zip(active, membership))})
    pairs = [{'seed_a': SEEDS[i], 'seed_b': SEEDS[j],
              'nmi': ig.compare_communities(memberships[i], memberships[j], method='nmi') if active else None}
             for i, j in itertools.combinations(range(len(SEEDS)), 2)]
    scores = [p['nmi'] for p in pairs if p['nmi'] is not None]
    result = {'revision': rev, 'versions': {'igraph': ig.__version__, 'leidenalg': leidenalg.__version__},
              'settings': {'partition': 'ModularityVertexPartition', 'weights': None,
                           'n_iterations': -1, 'seeds': SEEDS, 'nmi': 'igraph normalized mutual information'},
              'vertices': len(active), 'edges': len(edges), 'isolates': isolates,
              'runs': runs, 'pairwise_nmi': pairs,
              'pairwise_nmi_summary': {'min': min(scores) if scores else None,
                                       'mean': statistics.mean(scores) if scores else None,
                                       'max': max(scores) if scores else None}}
    out = Path(args.out); out.mkdir(parents=True, exist_ok=True)
    (out / 'leiden.json').write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')

if __name__ == '__main__':
    main()
