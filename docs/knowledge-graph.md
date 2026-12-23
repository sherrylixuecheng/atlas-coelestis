# Atlas knowledge graph · 知识图谱

[简体中文](knowledge-graph.zh-CN.md) · English

The graph distinguishes curated scientific relations, explicit proposition prerequisites,
and references recorded by the Lean export. A shared helper is a search signal. It does
not create a catalogue edge. All commands below read one **committed data revision**.
They leave Lean sources, catalogue records, proof snapshots and the website unchanged.

## Reproduce a run

From the repository root with Python 3.11 and Git, choose a **new** output directory.

```sh
python3.11 scripts/kg_run.py --rev HEAD --out build/kg-run
python3.11 -m unittest discover -s tests -p 'test_kg*.py'
```

Use a commit such as `a0bcbda1` in place of HEAD for a fixed input. Preserve the
analysis code version alongside the input revision when publishing results.
`run.json` is written only after all requested stages agree on the revision and
basic counts. If a stage fails, inspect its output and retry in a fresh directory.
The run checks existing exports. It does not rebuild Lean or certify scientific scope.

| Stage | Start here | What to inspect |
|---|---|---|
| P0 · [Evidence export](#evidence-export) | export/validation.json | Typed nodes and edges in JSON, GraphML and CSV. Read compiled-references.csv.gz alongside the default graph for full exported coverage. |
| P1 · [Structure](#structural-analysis) | structure/structure.json | Direction mixing, PageRank, betweenness, cores, communities and directed prerequisite depth. An isolated theory can still have a Lean proof. |
| P2 · [Comparison](#comparison-with-compiled-references) | compare/summary.json | Direct references, ordered parent pairs, field-disjoint overlap, edge switches, source controls and review forms. Keep the key separate from reviewers. |
| P3 · Exploration | explore/study.md and explore/exploration.json | Prerequisite branches, review candidates, author calculations and a queue for outstanding theories. |

The pipeline has no third-party dependency. The optional ten-seed Leiden analysis is a
separate research script, not part of this run; see [Optional Leiden sensitivity study](#optional-leiden-sensitivity-study).

## Explore without writing back

```sh
python3.11 scripts/kg_explore.py --rev a0bcbda1 --target NE-02.8 --known NE-02.3 --out build/kg-study
python3.11 scripts/kg_explore.py --rev a0bcbda1 --target CG-02 --out build/kg-boundary
```

* **Study path** follows every explicit `depends` branch at the requested level, prerequisites first.
  Use theory IDs with theories and numbered IDs with propositions. A known node stops traversal
  on its branch. Independent steps can appear consecutively. An empty list means no recorded
  prerequisite. Show the worksheet first, then consult the JSON evidence and draft notes.
* **Condition perturbation** for CG-02 compares the six row sums with α + 2β before and after removing the
  end coupling. The β = 0 control makes the two matrices identical. This calculation is
  specific to the example. Other targets receive questions for manual investigation.
* **Candidate relations** are ranked across the whole dataset irrespective of the study target. For each
  uniquely attributable declaration, keep directly referenced non-root theorems used by at
  most `--cutoff` of all distinct roots (default 0.01). Weight helper h by log(N / frequency(h)).
  Score each pair by the weight of the intersection divided by that of the union, including
  singleton helpers in the denominator. Keep the best witness per unordered theory pair with
  positive overlap. More witnesses can raise the maximum. Break score ties by ID.
  `catalogue_matches` counts already adjacent pairs in the first `--top` results (default 50)
  **before** removing known links. The separate candidate list excludes linked pairs.
  Check the witness declarations, physical assumptions and helper roles before proposing any
  relation. Unknown pairs are unlabeled. Catalogue overlap cannot measure discovery precision.
* **Todo order** prioritizes todo entries without outstanding direct prerequisites, then uses
  downstream todo reach. It ignores effort, available experts and unrecorded prerequisites.
  Neither the ranking nor a study route changes the catalogue.

To read the analysis, start with the denominators. Catalogue edges where A depends on B and
proof references where A cites B are counted separately. References are first deduplicated by
full declaration name, then those with a unique attribution are projected onto theory pairs.
The comparison starts from the catalogue and from the proofs separately. This shows which
relations need checking and also keeps prerequisite relations that have only teaching value.

## Evidence export

Run from the repository with Python 3.11 and Git.

```sh
python3.11 scripts/kg_export.py --rev HEAD --out build/kg-export
```

Use a commit ID in place of `HEAD` to reproduce an earlier export. The exporter resolves
the revision once and reads its committed catalogue, bibliography, source links, concepts,
pre-review notes and compiled-reference snapshot. Local changes and local Lean build
artifacts are outside the input.

### Files

| File | Contents |
|---|---|
| `graph.json` | Node-link graph with metadata and validation counts. |
| `graph.graphml` | GraphML projection with the same nodes and edges as the JSON graph. The `node_id` data field holds the stable graph ID. |
| `nodes.csv`, `edges.csv` | Matching tables. The `attributes` column and structured evidence values contain JSON. |
| `compiled-references.csv.gz` | All mechanically extracted declaration reference edges. IDs join to `nodes.csv`. |
| `validation.json` | Revision, schema version, counts, warnings, isolates and coverage information. |

The default projections contain the entire node set and omit only the high-volume compiled
reference edges, which live in the compressed companion file. Use
`--include-compiled-references` to embed those edges in each projection as well.
An isolated node in the default projection may have incident compiled references in the
companion file. The report counts isolates over the full graph.

### Relationships and evidence

| Edge | Meaning and source |
|---|---|
| `in_direction` | Catalogue theory assigned to a direction. |
| `depends`, `generalizes`, `approximates` | Curated theory claim, directed as recorded in the catalogue. A theory that `depends` on B points to B. A theory that `generalizes` B points to its special case B. A theory that `approximates` B points to B. |
| `equivalent` | Symmetric curated theory claim, stored once with `directed=false`. |
| `has_proposition` | Theory contains a permanently numbered proposition. Retired numbers retain their catalogue tombstones. |
| `proposition_depends` | Explicit prerequisite from one active proposition to another. |
| `declares` | Catalogue mapping from a theory or proposition to a named Lean declaration. |
| `compiled_root` | Declaration selected for that theory or proposition in the committed compiled snapshot. |
| `compiled_references` | Direct reference from a compiled theorem proof term to another selected theorem or axiom. |
| `source` | Source or file-selection locator recorded in the published site or proposition catalogue. |
| `cites` | Catalogue bibliography key and recorded identifiers. Historical attribution fields remain catalogue metadata. |
| `indexes` | Editorial concept-to-theory or concept-to-proposition link. |
| `has_assumption_note` | Working pre-review record attached by proposition ID and matching declaration name. Its existing assumptions, conclusion, scope gap and source locator are preserved as text. |

Each node and edge carries repository evidence. Document paths and record IDs or fields
locate catalogue and editorial records. A source node can also carry a pinned upstream URL
and declaration line. Declaration nodes are shared by exact Lean name within the snapshot
and carry a `compiled` flag indicating availability in the published reference data.
The partial proof snapshot retains theorem and axiom constants over a bounded expansion
from selected roots. Its `truncated` flag preserves evidence of additional references
outside the snapshot. An absent edge therefore cannot establish independence, and a
compiled reference alone does not establish a scientific prerequisite or equivalence.

Validation checks IDs, duplicate edges, endpoints, the catalogue and site agreement, and
compiled roots for proof-backed theorem propositions. It checks cycles separately for
theory derivation order, proposition prerequisites and compiled references. The
theory derivation check orients prerequisites and approximated theories before the
theories that use them, and general theories before their special cases. Statement-only
propositions are outside the compiled-root requirement. The report lists theories with
no curated theory links even when they have catalogue, source or proof edges elsewhere
in the graph. Pre-review notes are preliminary and carry no expert approval. Export
validation covers snapshot structure and provenance.

## Structural analysis

Run `python3 scripts/kg_structure.py --rev HEAD --out build/kg-structure` to write `structure.json`; `--rev` is resolved through `kg_export.load_snapshot`, so the analysis uses the committed snapshot rather than uncommitted changes. The JSON has deterministic ordering and no timestamp. Python 3.11 standard library only.

Vertices are all catalogue theories, including isolates. The undirected simple projection includes `depends`, `generalizes`, `approximates`, and `equivalent` links between distinct existing theories; direction, relation multiplicity and repeated links are collapsed. Missing endpoints are reported and excluded, as are self-links. Relation counts count valid non-self input links before projection. This projection mixes distinct semantic relations; its measures do not establish scientific dependence or importance.

* PageRank uses only directed `depends` edges from dependent to prerequisite, damping 0.85, uniform initial and teleport distributions, uniform redistribution of dangling mass, L1 tolerance 1e-12 and at most 1,000 iterations. Thus a high score indicates prominence as a recorded prerequisite. Convergence and iteration count are reported.
* Betweenness is unweighted, undirected shortest-path betweenness, normalized by the total possible unordered pairs excluding the vertex; disconnected pairs contribute zero. K-core is on the same simple projection; isolates have core zero.
* Direction assortativity is categorical Newman assortativity on undirected edge ends, with theory `dir` as the category; it is null if undefined. Isolates do not contribute.
* Dependency depth is the longest prerequisite chain on the directed dependency graph, with roots at zero. Cycles and all vertices downstream of cycles are unresolved and get null depth; this is not a claim that every unresolved vertex lies on a cycle.
* Communities use deterministic greedy modularity agglomeration, starting from singletons and repeatedly merging the pair with largest positive modularity gain, breaking ties by ID. This is a baseline, not Louvain or Leiden; it can find local optima and provides no connectivity or statistical significance guarantee. Isolates remain singleton communities. Modularity has a resolution limit, and results are sensitive to catalogue coverage and projection choices.

`metrics` maps theory IDs to their values. `communities` lists sorted IDs in each group; `hierarchy` reports maximum resolved depth and unresolved IDs. Metrics are descriptive of the catalogue snapshot, not validated research conclusions.

### Optional Leiden sensitivity study

This separate research environment is not a dependency of the standard-library scripts. Install the pinned `research/knowledge_graph/requirements.txt` into an isolated Python 3.11 environment, then run `python research/knowledge_graph/leiden_analysis.py --rev HEAD --out build/kg-leiden`. The output records the resolved commit, package versions, all seeds and memberships, 45 pairwise scores, and excluded isolate IDs. The graph uses the same simple undirected projection above; the program checks its edge count, isolate count and all active vertex degrees against `kg_structure.analyze`.

Leiden uses python-igraph 1.0.0 and leidenalg 0.12.0, unweighted `ModularityVertexPartition`, `n_iterations=-1` (until no further improvement), and fixed seeds 0–9. Isolates are excluded from clustering and comparisons; they are reported separately. Direction alignment uses igraph's normalized mutual information (NMI) between the active vertices' communities and catalogue direction labels. Stability uses the same NMI for every pair of seeded partitions. Higher NMI means greater agreement; these scores are descriptive, not a test of significance or evidence for a scientifically correct partition. Ten seeds examine optimization variability only; they do not measure uncertainty from missing links, projection choices, resolution, or direction labels. Modularity has a resolution limit.

## Comparison with compiled references

```sh
python3 scripts/kg_compare.py --rev a0bcbda1 --out build/kg-agent-compare
python3 -m unittest discover -s tests -p test_kg_compare.py
```

The comparison reads committed `site/sky.json` and `site/interior.gz` from a
single resolved Git revision. The output records the commit and the proof
export's Lean toolchain. The command uses the published data and does not
rebuild Lean or update a snapshot. A fresh run writes CSV and JSON files to the
output directory.

### One declaration, several scientific contexts

Within a Lean environment the fully qualified constant name identifies the
declaration. Keep one active proposition for it. To index the result under
another theory, add `crosslist = ["RS-09.1", "RS-09.2"]` to that theory
(as in ES-03). Keep retired IDs and their migration notes. A cross-listing
does not create another proposition, prerequisite, proof call or review.

The typed export links a theory to the active proposition via `crosslists`.
The sky and compact theory exports retain the IDs on the theory. In
`roots.csv`, `parents` records ownership and `crosslisted_in` records
additional catalogue entries. Join either set to theory IDs to find their
directions. Only ownership determines the primary attribution matrix.
`crosslisted_declarations` counts each matched declaration with at least
one additional listing once. It is not an extra term in the root total.

Older revisions may still assign several active IDs to one declaration.
For these, retain every owner and do not pick one by input order. Even
if one mapping fails to match, a surviving match cannot establish unique
ownership. Strict analyses require exact agreement with the snapshot.

### Units and coverage

- An active numbered proposition matches a compiled root when both exports
  give the same ID and exact Lean declaration name and the compiled node's
  outgoing references are complete. Blank, absent, mismatched and truncated
  roots cannot support conclusions about direct references. Exclusions are
  counted in `summary.json`.
- The declaration is the unit for counting references and helper frequency.
  Multiple matching IDs for the same declaration are retained in `roots.csv`
  and contribute one declaration. A declaration with more than one parent
  remains eligible for the declaration-level comparison. Calls involving such
  declarations have ambiguous attribution and are excluded from theory,
  direction and field comparisons.
- An edge in `direct-calls.csv` is a unique directed constant reference from
  one matched declaration's compiled proof value to another matched
  declaration. It excludes self-loops, indirect paths, dependencies on
  definitions and references outside the matched roots. Terms such as
  “call” and “caller” denote this compiled reference throughout.
- A direction pair is disjoint only if both field sets are nonempty and their
  intersection is empty. The matrix counts declaration edges from row to
  column, including those whose endpoints have the same theory.
- The theory crosswalk compares directed edges among theories that each have
  at least one unambiguous matched root. It keeps the catalogue's written
  subject-to-object order, such as “A approximates B” as A to B, and treats
  equivalence symmetrically. These orientations are specific to the comparison.
  For distance alone, all four editorial relations form an undirected graph
  using the full catalogue, including theories without a matched root.
- The proposition crosswalk compares directed `depends` edges after
  collapsing alias IDs to Lean names. It retains the original proposition ID
  pairs as evidence and counts dependencies that collapse to self-edges.
  Neither crosswalk infers a scientific relation from a compiled reference.

The crosswalks distinguish exact overlap, catalogue-only edges, edges with
evidence in the reverse orientation and compiled references with no catalogue
edge in either orientation. The last category supplies unreviewed candidates.
A curated-only row means a direct reference was not observed in the matched
snapshot. It does not rule out an indirect reference, a call to an unnumbered
result or a scientific link that needs no proof reference.

### Controls

- `null-draws.csv` contains 199 draws by default from an edge-switch chain on
  directed cross-theory pairs. Each accepted switch replaces A→B and C→D
  by A→D and C→B, forbids loops and duplicate edges, and preserves every
  theory's observed in-degree and out-degree. The chain uses 20 proposals
  per edge for burn-in and 10 between draws. The seed is configurable
  through `--seed` and the count through `--draws`. The output reports the
  mean, range, and add-one upper and lower tail fractions. The chain does not
  constrain source or direction mixing. The draws are descriptive controls
  and their tail fractions are not calibrated significance tests.
- `helper-frequencies.csv` counts how many matched roots refer directly to
  each helper. `disjoint-field-overlap.csv` counts unordered pairs within
  disjoint nonempty direction-field sets. It reports any shared dependency,
  pairs sharing only `congrArg`, pairs sharing something other than
  `congrArg`, and pairs sharing at least one other dependency under each of
  three global frequency ceilings (10%, 5%, 1%, rounded down). The
  ceilings are fixed when omitting sources.
- The source category uses explicit Lean library prefixes on propositions
  and identifies source-free `Coelestis.` declarations as local. A
  declaration with uncertain or conflicting sources is assigned to the
  unknown stratum. Both `theory-source-controls.csv` and the helper-overlap
  table report same-source and different-source counts and one omission per
  known source. A pair may occur in more than one direct-reference source
  stratum when different declaration pairs connect its theories. Source
  labels describe compilation provenance and do not establish independent
  scientific evidence.

### Human review material

`review-blinded.csv` contains up to 30 unordered theory pairs from each
available crosswalk stratum, shuffled with the specified seed and the A/B
order randomized. When both orientations are eligible, selection favors
the orientation with more references, then uses theory IDs to break a tie.
The sheet contains theory IDs and titles, with blank fields for scientific
relation, direction and supporting reasoning. Send this sheet alone to
reviewers and retain `review-key.csv` separately. The key records the
ordered pair and its sampling stratum. The sample includes controls and is
for qualitative review. There are no reviewer decisions or validation results
in these files. Shared helpers and missing curated links require scientific
assessment before they can support claims about reuse or curation.
