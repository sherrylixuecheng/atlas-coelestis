#!/usr/bin/env python3
"""Deterministic structural analysis of the theory catalogue graph."""
import argparse
from collections import Counter, deque
import heapq
import json
from pathlib import Path

RELATIONS = ('depends', 'generalizes', 'approximates', 'equivalent')


def analyze(sky):
    theories = {t['id']: t for t in sky['theories']}
    nodes = sorted(theories)
    adjacency = {v: set() for v in nodes}
    dep = {v: set() for v in nodes}
    counts = Counter()
    missing = []
    for v in nodes:
        for relation in RELATIONS:
            for w in theories[v].get(relation) or []:
                if w not in theories:
                    missing.append([v, relation, w])
                elif v != w:
                    counts[relation] += 1
                    adjacency[v].add(w)
                    adjacency[w].add(v)
                    if relation == 'depends':
                        dep[v].add(w)
    n = len(nodes)
    m = sum(map(len, adjacency.values())) // 2
    # PageRank follows dependent -> prerequisite; dangling mass is uniform.
    rank = {v: 1 / n for v in nodes} if n else {}
    iterations = 0
    for iterations in range(1, 1001):
        dangling = sum(rank[v] for v in nodes if not dep[v])
        new = {v: (0.15 + 0.85 * dangling) / n for v in nodes}
        for v in nodes:
            for w in sorted(dep[v]):
                new[w] += 0.85 * rank[v] / len(dep[v])
        rank_delta = sum(abs(new[v] - rank[v]) for v in nodes)
        rank = new
        if rank_delta < 1e-12:
            break
    # Brandes, undirected, normalized by (n-1)(n-2).
    between = dict.fromkeys(nodes, 0.0)
    for source in nodes:
        stack, queue = [], deque([source])
        pred = {v: [] for v in nodes}
        dist = {source: 0}
        sigma = dict.fromkeys(nodes, 0.0)
        sigma[source] = 1.0
        while queue:
            v = queue.popleft(); stack.append(v)
            for w in sorted(adjacency[v]):
                if w not in dist:
                    dist[w] = dist[v] + 1; queue.append(w)
                if dist[w] == dist[v] + 1:
                    sigma[w] += sigma[v]; pred[w].append(v)
        delta = dict.fromkeys(nodes, 0.0)
        while stack:
            w = stack.pop()
            for v in pred[w]:
                delta[v] += sigma[v] / sigma[w] * (1 + delta[w])
            if w != source:
                between[w] += delta[w]
    if n > 2:
        between = {v: between[v] / ((n - 1) * (n - 2)) for v in nodes}
    degree = {v: len(adjacency[v]) for v in nodes}
    remaining = degree.copy(); heap = [(degree[v], v) for v in nodes]; heapq.heapify(heap)
    core = {}; level = 0
    while heap:
        d, v = heapq.heappop(heap)
        if v in core or d != remaining[v]: continue
        level = max(level, d); core[v] = level
        for w in adjacency[v]:
            if w not in core:
                remaining[w] -= 1; heapq.heappush(heap, (remaining[w], w))
    # Categorical assortativity from oriented edge ends.
    ends = Counter(); same = 0
    for v in nodes:
        for w in adjacency[v]:
            ends[theories[v]['dir']] += 1
            same += theories[v]['dir'] == theories[w]['dir']
    expected = sum((x / (2*m))**2 for x in ends.values()) if m else 0
    assort = ((same / (2*m) - expected) / (1 - expected)
              if m and expected < 1 - 1e-15 else None)
    # Deterministic greedy modularity merges; no random seed or external package.
    communities = {v: {v} for v in nodes}
    if m:
        totals = {v: degree[v] for v in nodes}
        links = Counter(tuple(sorted((v, w))) for v in nodes for w in adjacency[v] if v < w)
        while links:
            gain, a, b = min((-(edges / m - totals[a]*totals[b]/(2*m*m)), a, b)
                             for (a,b), edges in links.items())
            if gain >= -1e-15: break
            communities[a].update(communities.pop(b)); totals[a] += totals.pop(b)
            newlinks = Counter()
            for (x,y), e in links.items():
                x = a if x == b else x; y = a if y == b else y
                if x != y: newlinks[tuple(sorted((x,y)))] += e
            links = newlinks
    groups = sorted((sorted(g) for g in communities.values()), key=lambda g: (-len(g), g[0]))
    # Kahn layers from prerequisites, unresolved nodes include cycles and their descendants.
    dependents = {v: set() for v in nodes}
    for v in nodes:
        for w in dep[v]: dependents[w].add(v)
    pending = {v: len(dep[v]) for v in nodes}; depth = {v: 0 for v in nodes if not pending[v]}
    queue = deque(sorted(depth))
    while queue:
        v = queue.popleft()
        for w in sorted(dependents[v]):
            depth[w] = max(depth.get(w, 0), depth[v] + 1)
            pending[w] -= 1
            if not pending[w]: queue.append(w)
    unresolved = sorted(v for v in nodes if pending[v])
    return {'nodes': n, 'edges_undirected': m, 'relation_counts': dict(sorted(counts.items())),
            'missing_targets': sorted(missing), 'isolates': sum(not adjacency[v] for v in nodes),
            'pagerank_iterations': iterations if n else 0, 'pagerank_converged': not n or rank_delta < 1e-12,
            'direction_assortativity': assort, 'communities': groups,
            'hierarchy': {'unresolved': unresolved, 'max_depth': max((depth[v] for v in nodes if not pending[v]), default=0)},
            'metrics': {v: {'degree': degree[v], 'pagerank': rank[v], 'betweenness': between[v],
                            'core': core[v], 'dependency_depth': None if pending[v] else depth[v]} for v in nodes}}


def main():
    parser = argparse.ArgumentParser(); parser.add_argument('--rev', default='HEAD'); parser.add_argument('--out', required=True)
    args = parser.parse_args()
    from kg_export import load_snapshot, resolve_revision
    revision = resolve_revision(args.rev)
    sky, _proof = load_snapshot(revision)
    result = dict(revision=revision, **analyze(sky))
    output = Path(args.out); output.mkdir(parents=True, exist_ok=True)
    (output / 'structure.json').write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')

if __name__ == '__main__': main()
