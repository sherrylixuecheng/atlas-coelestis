# Importing upstream Lean proofs

`admit.py` is a Python 3.11+ command. It needs Git, authenticated GitHub CLI,
and Atlas's pinned Lean/Lake environment. The Python code uses the standard
library. Run from the repository root with `python3`, `lake` and `lean` on PATH.

## Batch admission workflow

Start from [screen-merged.csv](../../census/survey/screen-merged.csv). It is a continuously
updated screening ledger, not a count of admitted proofs. One repository can have several
rows; handle them together by normalized GitHub repository name. Check the current
catalogue, the source libraries, existing claims and sessions in progress. Each subagent
takes 5 libraries. Before claiming, check `build/admission-claims/` and create the claim
directory atomically to avoid duplicate local claims.
Claims are valid only for sessions that share this workspace and follow this convention.
Record the repository, session and state, and keep them until the merge is finished.
Do not overwrite other sessions' changes.

`build/admission-prep/` paths in the screening ledger point to temporary investigation material inside the workspace; `build/` is not published with the repository. They only mark where something was checked on this machine and should not be treated as evidence accessible to public readers. Public citations should use pinned commits, upstream links and the source and licence records kept in the repository.

### Select by proposition

Choose the scientific propositions first, then locate the Lean modules that contain their
declarations. A recipe's `modules` lists only these modules and the modules they import
directly or indirectly that actually need copying, ordered with dependencies first. Reuse
existing dependencies such as Mathlib directly.
Do not copy whole repositories, and do not add a Lake dependency on an entire upstream
project just to admit a result. Keep the attribution and original file header of every
source file, together with LICENSE, NOTICE and similar notices. Manual ports likewise record
each file's original path, pinned commit and local changes. If files from the same source
already exist, reuse the existing source ID, and check the version before adding files by hand.

Look in Atlas, Mathlib and already vendored dependencies first. If a dependency listed in the
recipe matches a local module in both path and file content, the tool reuses the existing
file, records both sources in `PORTING.md`, and builds that dependency before verification.
If the target module already exists, go back to the original source to register the
propositions. Stop and check when the same name has different content or there are several
candidates. Substituting a different path or a different definition requires separately
verifying hypotheses, types and conclusions, recording the adaptation and rebuilding.
Do not rewrite a third-party proof on the basis of a matching name alone.

`admit.py` starts at the modules named by the selected propositions. It follows ordinary
single-line Lean header imports within the recipe, rejects unrelated or unresolved modules,
and records selected files and dependencies separately in PORTING.md. Only selected modules
go into a new entry such as `CoelestisImports/Admissions/QM_42.lean` for QM-42.
Use the same layout for manual admissions. Keep the shared `CoelestisImports.lean`
stable while builds run. The existing Lake glob compiles each entry independently.
A local Lake target groups the copied files for building. Catalogue and Lake
configuration edits still require a fresh proposal if their inputs change.
Unusual import syntax needs inspection. Lean verification still checks dependency resolution.
When upstream declarations conflict, isolate the affected imports in a separate
`CoelestisImports/<Group>.lean` file and run `lake build CoelestisImports` to check all
groups. Include transitive consumers of the conflicting declarations in that group.
An import path establishes a file dependency, not logical necessity for every theorem in it.

### Workspace audit

Run `python3.13 scripts/check_vendor_imports.py --report build/vendor-imports.tsv`
with the pinned Lean toolchain on PATH. This also runs in `scripts/check.sh --lean`.
The audit parses headers without executing vendored code. It rejects duplicate imports,
unreferenced files, modules reachable only through the import root, and redundant
direct imports that are not catalogue anchors.
A `lake-only` module supports an explicit library target outside the catalogue and
local and site reference closure. The audit includes concordance and metamorphosis sources. Inspect that target, its provenance and downstream uses before
considering removal. The report is not a list of files to delete.

### Screening and status

- Only concrete scientific results in physics, chemistry and materials science. Exclude pure
  mathematics, general-purpose tools, forks, and projects with only programs or unproved
  `Prop`s. A name or README does not establish scientific content.
- Prefer pinning the commit of a formal GitHub Release, and check the licence, third-party
  notices, source and dependencies. An author's version tag cited directly by the paper may
  serve as the version basis for a manual selection. Record the tag, the full commit, the
  corresponding paper and the GitHub Release status, check the licence scope of each selected
  file one by one, and complete the same verification.
  A Zenodo version archive published by the author may also be used for a manual selection,
  but verify the link between the author and the repository, the version DOI, and that the
  licence covers the selected sources, and compare each file against the pinned GitHub commit.
  Record the archive checksums and the comparison result, and do not label a Zenodo archive
  as a GitHub Release.
  When there is no traceable version, the licence is unclear, proofs are missing or the code
  cannot be verified safely, record the reason for deferral and do not count it as admitted.
- `hold-insufficient-evidence` is for a deferral with a real evidence gap; state what is missing.
  `exclude-no-physical-lean-result` is for projects with no relevant proof.
  `review-possible-overlap` is for projects where a potential duplicate or relation has been
  found and needs a decision; distinguish clearly between awaiting verification and verified,
  awaiting merge. Results that qualify and have no conflict continue to verification and admission.
- `admitted-selected` means the selected declarations have been merged. When `merge_screen.py`
  is rerun, these four manual screening outcomes are kept per repository and field, and the
  admission mapping is recomputed from the current catalogue and source tables.
- For each proposition, check the definitions, hypotheses, conclusion, version and how it
  differs from existing theories. Reuse identical declarations. For special cases,
  generalizations and prerequisite relations, record the evidence first and hand it to
  GPT-6.2 Sol medium for a single merge.
  Do not infer proposition dependencies from names, and do not take permanent IDs in advance.
- Use the selected Lean theorem as the entry point and import only the definitions, lemmas
  and transitive dependencies that the declaration needs. Do not bring in unrelated modules
  because they belong to the same upstream repository. Imports confirmed unused by
  compilation may be removed; record the porting changes, keep the licence, and recheck the
  axioms of the target declaration. Where needed, keep a coarser upstream file to satisfy
  Lean module dependencies, and note the declarations in it that were not selected.

### Verification, writing and handoff

Follow the three steps below. After reviewing the source, compile the target and its
dependencies in a suitably isolated environment and check the target's `#print axioms`;
only `propext`, `Classical.choice` and `Quot.sound` are accepted.
Do not run upstream scripts directly. Toolchain ports must record per-file changes and the
model that actually made them. Unchanged imports keep the upstream source and do not fill in
a proof author for this project. Pre-review does not replace human scientific review.

At the end of each batch, update all rows for that repository in the CSV, keeping the
original evidence and existing mappings, and state the pinned version, scientific scope,
verification result and remaining issues. After admission, fill in `atlas_import`,
`library_ids`, `theory_ids` and `proposition_ids`, and leave other sessions' rows and fields
unchanged. Hand the replayable recipes, logs and deduplication suggestions to the merger.
When merging, re-read the shared files, check IDs and dependencies, then update the catalogue,
import entries, source records and pre-review records.
Run the catalogue, proposition history and relevant build checks. While work runs in
parallel, do not generate the shared proof snapshot and do not commit on your own.

At the end of each batch, run `python3.13 scripts/survey/merge_screen.py` and check the
[exported Lean libraries](../../census/survey/used-libraries.csv) against the pinned commits.
The original repository, licence and version are maintained in the source register, and
search evidence in the per-field tables. Used libraries with no search record are added to
the merged list automatically. See the [export notes](../../census/survey/README.md) for the
fields. Do not edit the exported files directly.

## Select a physical result

Start from `build/github-sweep/physical.csv`, produced by the [public repository sweep](README-sweep.md).
Compare each row against the original Lean declarations, hypotheses and definitions, then
check the catalogue, imported modules and existing propositions. Theories with the same name
may use different models or normalizations. List as candidates only results that directly
concern physics, chemistry or materials science. Pure mathematics, general-purpose tools and
scientific claims supported only by a repository title are out of scope.

The shortlist is for discovery. Check the release commit separately from
the default branch. Choose explicit, permanent theory and proposition IDs.
Keep an existing `todo` ID only if its exact name and setting match. A new ID
in a recipe does not reserve it. Leave the model author field empty for
unchanged upstream work. Scientific pre-review notes are not human approval.

## Three steps

1. **Prepare**. Copy [blasius.toml](blasius.toml) as a template for a new result or
   [ising.toml](ising.toml) for a replay. The Blasius example concerns
   existence and uniqueness on a half-line under coefficient-one scaling.
   Both examples now replay existing entries. Use a fresh ID and recheck the current catalogue for new work.
   FL-23 asks for a similarity reduction with a different scaling.

   ```sh
   python3 scripts/survey/admit.py scripts/survey/blasius.toml
   ```

   Inspect the downloaded files, licence and `proposal.patch` under the printed
   `build/imports/<library>/<digest>/` path. No upstream program runs in this step.
   The patch includes catalogue entries, original files, PORTING.md, library
   registration, Lake imports, review notes, and import documentation.
   For a first import, give every proposition an explicit role, assumptions,
   conclusion, scope limits and title assessment. Do not use a title assessment
   to record human review.

2. **Verify**. Only after inspecting the code, use the final 64-character
   path component as DIGEST. Lean elaboration can execute macros. A temporary
   directory is not a security sandbox. Use an isolated environment for
   unfamiliar sources. Verification uses the staged files without refetching
   them. It compiles modules in the given order with the local toolchain,
   checks the named declarations with `#print axioms` and writes `axioms.txt`.
   Only propext, Classical.choice and Quot.sound are accepted. No upstream
   lakefile, scripts or workflows are run.

   ```sh
   python3 scripts/survey/admit.py scripts/survey/blasius.toml --verify DIGEST
   ```

3. **Apply**. After reviewing the exact diff, add `--apply` to step 2.
   The script rechecks the digest, recompiles, recomputes the patch and uses
   `git apply` without staging or committing. Conflicts require a fresh proposal.
   It runs the library and import-root builds, proposition history and
   `scripts/check.sh`. Integration failures leave the applied changes in the
   worktree for inspection. Check the reported result before committing.
   No proof snapshot is generated. A matching vendored recipe is a read-only replay.

## A previously unlisted repository

Add this table to the recipe, replacing the illustrative values. Specify the
full upstream commit ID (40 or 64 hexadecimal characters) at the top of the recipe. Forks are excluded. Use an exact public
GitHub URL. The pinned root LICENSE and lean-toolchain must match the record.
List any additional root attribution files in a top-level `notices` array.

```toml
[upstream]
repo = "https://github.com/OWNER/REPOSITORY"
license = "Apache-2.0"
pin = "v4.36.0"
```

For a registered reference library the commit must agree with the pinned
release audit under `census/survey/`. For an unlisted repository the patch adds
a raw source record. The selected module checks do not certify the whole release.
Only unchanged MIT or Apache-2.0 imports are supported. Module paths are
relative to the repository root unless registered in `check_catalog.upstream_path`
(e.g. HubbardMoments uses `lean/` for modules and the toolchain file). Supply all local dependencies before their consumers. When a module
requires porting, a nonstandard source root, multiple package licences, or a
change to an existing proof, follow [the manual import process](../../docs/imports.md).
Record any adaptations and their actual author separately. The script does
not adjudicate novelty, physical validity, or legal compatibility.

Run offline tests with `python3 -m unittest discover -s tests -p test_admit.py`.


## Selected imports and open dependencies

| Catalogue | Selected scope | Replayable recipe |
|---|---|---|
| FL-26 | Existence and uniqueness for the Blasius boundary value problem on a half-line | [BlasiusWeyl](blasius.toml) |
| BC-13 | Wyman linkage integral. The steady-state diffusion formula from the same source is already covered by CE-06.5 | [Chemlib](chemlib-wyman.toml) |
| CD-27 | Fourth-order spectral moments of the projected Hubbard model on a finite square torus | [HubbardMoments](hubbard.toml) |
| KN-15 | Four positive steady states and their linear stability for a specified seven-reaction network | [ZeroOneCRNT](zeroone-crnt.toml) |
| EA-26 | One-sided instability of a constant-load phase-field model along a specific cosine perturbation | [LeanPF](leanpf.toml) |
| EA-27 | Crack speed and threshold for a harmonic elastic continuum rod. The parameter special case of the discrete chain is not yet imported | [LatticeFracture](fracture.toml) |

The table lists selected declarations only. Replaying a recipe checks the pinned files and
catalogue mapping. It does not indicate human scientific approval or whole-library coverage.
The [selection ledger](../../census/survey/physical-selection.csv) records remaining scope and
dependency questions. [EA-25](leansolid.toml) records both the abstract weak-solution result
and the C¹ boundary version with geometric surface tractions. The LeanSolid sources are
unchanged. Its [PDEAtlas](../../vendor/BettiPDE/PORTING.md) and
[SymLean](../../vendor/BettiCAS/PORTING.md) dependencies are vendored separately.
The recipe selects the LeanSolid files only. To verify the complete port locally,
run `lake build LeanSolid CoelestisImports` with the dependency sources present.

[DF-23](formalchem-pde.toml) selects the continuum stability estimate and a separate
criterion for vanishing of the two-state seminorm. The second declaration assumes
a fixed spin component is nonzero almost everywhere for at least one state.
See the [three dependency ports](../../vendor/FormalChemPDE/PORTING.md). Neither selected
declaration was edited. Build the selection with `lake build FormalChemPDE CoelestisImports`.

**Manual ports.** [CD-28](fermionic.toml) records upstream declarations. Its
dependencies required proof adaptations, so this recipe cannot replay the entire port
through the unchanged-source workflow. See the exact edits for
[FermionicLean](../../vendor/FermionicLean/PORTING.md). QI-06 was also ported by hand; its
edits are listed in [LocalityLean](../../vendor/LocalityLean/PORTING.md). It also uses
modules from LinearAQFT, LocalAlgebrasLean and BosonicLean. The added BosonicLean module has identical bytes at both pins.
