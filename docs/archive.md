# Archive rehearsal

Atlas Coelestis is a work in progress. This is a **local review copy**. The script reads the local Git history and explicitly selected files. It makes no upload, creates no Zenodo record and reserves no DOI.

## Prepare

From the repository root, choose a fresh output directory (one that does not yet exist) for each run. Python 3.11 and Git suffice for a source selection.

```sh
work=$(mktemp -d)
python3.11 scripts/prepare_archive.py "$work/source"
```

To include the static site, inspect the fresh build before adding it with `--site`.

```sh
bash scripts/build_pages.sh "$work/web"
python3.11 scripts/prepare_archive.py "$work/illustrated" \
  --site "$work/web"
(cd "$work/illustrated" && shasum -a 256 -c SHA256SUMS)
```

- **source/** — Git HEAD only. Selected project Lean files, catalogue, references, explanations, toolchain and dependency records, project licence and upstream notices. This is a review selection, not a standalone build or verification package: external implementations and verification scripts are omitted, as are `docs/generated/formalchem-blobs.json` and `vendor/FormalChem/formalization.yaml`. It cannot independently verify FormalChem source mappings. Return to the recorded commit in the original repository for a build and mapping checks. Statements and proofs have distinct admission rules in [contribution guide](../CONTRIBUTING.md).
- **attachments/** — The optional site comes from the supplied build directory and may include uncommitted changes. The site allowlist rejects extra paths and symlinks.
- **REVIEW.json** — Inside and beside the ZIP. `source_commit` identifies the files under `source/`. When a site is present, `attachments.site` records its unknown source revision and unverified correspondence to the selected sources. The manifest lists payload paths, sizes and SHA-256 digests. Empty deposit metadata fields are prompts for review. Keep edits in a separate working copy. **SHA256SUMS** checks the ZIP bytes.

## Before any public deposit

1. Confirm the scope, resource type, title, description, ordered creators, date of first publication, version and access. Keep software and data separate if their credits or permissions differ. The local checklist includes editorial fields beyond the repository’s required fields. See [Zenodo’s deposit form guide](https://help.zenodo.org/docs/deposit/create-new-upload/) and [publication dates](https://help.zenodo.org/docs/deposit/describe-records/publication-date/).
2. Inspect every file for credentials, private information and correspondence with the intended revision. Verify source attributions and rights for each component, including embedded Lean excerpts, fonts, portraits, diagrams and any third-party media. Preserve applicable licences and notices. Resolve uncertain material before public distribution.
3. Record the build and comparator results actually obtained for the revision. Keep unverified claims, partial imports and missing proofs visible. Add existing related identifiers only after verification. The integrity check makes no scientific assessment.
