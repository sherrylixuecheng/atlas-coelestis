# Literature discovery and verification

Search by publication and review each proposition separately. One work may support several claims, and a claim may need several sources. The discovery tools leave the catalogue and review decisions unchanged.

## Admission criteria

1. **Scientific context.** Identify the physical quantity, chemical system, material property or quantum information task that gives the result meaning.
2. **Source.** Trace the claim to a paper, book or authoritative review. Record authors, year, title, identifier and version. Read the cited passage before assigning credit.
3. **Statement.** Specify objects, quantifiers, parameters and equality conditions. Distinguish a theorem from a model assumption, empirical law or numerical observation.
4. **Scope.** Give units, normalization, boundary and initial conditions, approximations and exclusions. Separate inputs from conclusions.
5. **Overlap.** Compare the catalogue, vendored code, [imports](../docs/imports.md), [census](../docs/generated/census.md) and Mathlib. Reuse equivalent results. Describe what changes in a special case, generalization or approximation.
6. **Evidence.** Record the relevant page, equation or theorem, any extra derivation, corrections and unresolved gaps. Defer unsupported claims. Keep Lean readiness separate from the human decision, reviewer, date and rationale.

Identify the type of claim and its decisive conditions. For a law or theorem, specify the model. For a criterion, give each implication. For a bound or identity, check constants and equality. For existence or uniqueness, fix the solution space. For evolution or conservation, specify the time interval. For model correspondence, state what the map preserves. For approximations or limits, give convergence or error conditions. For a counterexample, identify the claim it rules out.

For example, [PL-02](../catalog/45_Plasma.toml) distinguishes a screening length derived under linearization from a planar exponential solution. The [three-dimensional point-charge result](../Coelestis/Plasma/DebyeYukawa.lean) has a different geometry. Check the exact equation in the source before crediting either result.

## Reference queue and search

Run from the repository root with Python 3.11 or newer.

```sh
python3 scripts/literature/queue_refs.py
python3 scripts/literature/run.py search 'Density-Functional Theory for Fractional Particle Number: Derivative Discontinuities of the Energy' --provider crossref --limit 3
python3 scripts/literature/run.py search 'Fractional spins and static correlation error in density functional theory' --provider openalex --limit 2
python3 scripts/literature/run.py search 'id:0805.1724' --provider arxiv --limit 1
python3 scripts/literature/run.py citations W2065832042 --relation references --limit 2
python3 scripts/literature/run.py citations W2065832042 --relation cited_by --limit 2
python3 scripts/literature/run.py merge build/literature/*.json > build/literature-report.json
python3 scripts/literature/verify.py
```

The queue command overwrites the three local lists in `build/reference-queue/`. It finds missing `ref` fields. Recheck the current entry before editing and keep notes separately. Search sends queries to the selected provider. Use `OPENALEX_API_KEY` if required. Space arXiv calls at least three seconds apart. Save old caches before using `--refresh`.

Merge reads local caches. Citation edges point from citing to cited works. Check conflicting identifiers, title matches, corrections and retractions manually. An empty match cannot establish novelty.

Offline verification reads local records in `literature/reviews/`. Inspect `pending.json` and `lean-files.json` in the queue directory. Unmatched identifiers are leads for review. A file may contain several results with different sources.

## Citation roles

Use API metadata for keys in `catalog/refs/<catalogue stem>.bib`. Choose `original`, `proof`, `model`, `derivation`, `conjecture`, `background` or `formalization` for the specific use of each work. Leave unknown roles unclassified.

```toml
ref = ["cao2022matrixproduct"]
ref_roles = [
  { key = "cao2022matrixproduct", role = "conjecture", locator = "arXiv:2012.15691v2, p. 25, Problem 5.2(b)", scope = "The paper poses the question. QI-49.1 treats the reversal-matrix case for 2 ≤ s ≤ q.", propositions = ["QI-49.1"] }
]
```

Use `ref` for unique bibliography keys. Each optional `ref_roles` record needs a listed key, one role, a passage or software locator, and a scope note. Omit `propositions` for theory-level context. A list narrows the link to active or explicitly cross-listed propositions. A citation alone does not establish who first discovered a theory or whether its Lean statement has passed review. Keep `from`, `by` and `reviewed` independent.

Run `python3 scripts/check_catalog.py` and then `python3 scripts/export_sky.py`. See [provenance](../docs/provenance.md) for attribution and review rules.
