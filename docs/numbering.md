# Catalogue numbering

The `stage` in [numbering.toml](../catalog/retired/numbering.toml) controls renumbering. Cite the catalogue revision with IDs. Use [crosslist](knowledge-graph.md#one-declaration-several-scientific-contexts) for a declaration shared between fields.

During `curation`, append one migration batch per simultaneous change. Update inbound references in the same change. Ordinary additions to previously unused numbers need no migration. After the project owner explicitly freezes the catalogue, change the stage to `frozen` in a separate revision. New IDs remain possible, but existing numbers cannot be reassigned.

## Migration during curation

Append a batch to the numbering file and edit the catalogue in the same revision. This hypothetical example moves a proposition to a retired slot.

```toml
[[migration]]
reason = "Move the second proposition into the retired first slot"
reuse = ["XX-01.1"]
moves = { "XX-01.2" = "XX-01.1" }
```

- Moves take effect simultaneously, including swaps. Moving a theory preserves proposition suffixes unless a full destination is given. Preserve declarations, sources, files and kinds. Rename the theory separately.
- List retired slots in `reuse` and remove their old tombstones. Preserve child tombstones unless explicitly reused. Omit `moves` when filling a retired slot with new material.
- Check links, dependencies, citations, explanations, source locations, tests and exports. Never transfer a review signature to different content. The checker cannot update prose.
- Keep batches append-only. Freeze separately after the last migration passes CI. Once frozen, retain tombstones permanently and never reopen curation.

## Checks

```sh
python3 scripts/check_proposition_history.py --base HEAD
python3 scripts/check_catalog.py
python3 -m unittest discover -s tests -p 'test_proposition_history.py'
```
