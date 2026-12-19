# Proof provenance and releases

A star records a theory in a specified setting. It may contain several [individually numbered propositions](proposition-candidates/). Its status describes coverage. Its Lean files can have different histories. A local wrapper and the upstream result it calls belong on the same page, with separate credits. The formalization status (how much is covered), the contribution type (what this project did) and the file comparison (whether a file was changed) are recorded separately. The authors of the historical literature, the authors of the Lean code and the curators of the star map are also credited separately.

<a id="drafts"></a>
## Proof progress

- `todo` covers targets still awaiting a local draft or import. It says nothing about whether a problem is open in science.
- `port-pending` records copied upstream files awaiting Atlas verification. Each `port_sources` anchor identifies a vendored `library:Module#theorem`. After verification, review the scope before moving the anchors into `from` and choosing an admitted status.
- `proof-written` lists the specific files in `draft_modules`. Each module needs a statement, proof source and test file. A draft may cover a restricted case. Read its hypotheses before using it. File checks cannot certify a build or a comparator run: even when all three source files exist, the build, comparator and admission record still need checking.
- `proved-partial` points through `crosslist` to at least one numbered result owned by another `proved` entry, and covers only the special cases or intermediate results listed there. Only link a result after checking its scientific relevance. Related work alone does not establish coverage. Both local and imported partial entries can list additional unverified files in `draft_modules`. These do not change the admitted scope.
- All four statuses count as pending in the README. None satisfies a full prerequisite. Credit stays on the proof owner. Human review is separate.

## Citation roles

[Seven citation roles](../literature/README.md) distinguish original statements, proofs, models, derivations, conjectures, background and formalizations. A role belongs to a theory–work link, optionally narrowed to numbered propositions, so the same work can play different roles for different theories. The role explains why the entry cites the work. For a publication of formalization results, also record the Lean source in `from` or the local author in `by`. Source code attribution and human review remain independent: a role does not replace `reviewed`.

<a id="extensions"></a>
## ✦ Imported & extended

A port can make an existing proof compile; port fixes are recorded with `fixed_by`. A scientific extension adds a conclusion that can be checked on its own. In [PL-02](../catalog/45_Plasma.toml), Stoodfast supplies the linear electrolyte response and planar screening result. [PL-24](../Coelestis/Plasma/DebyeYukawa.lean) connects the response to the three-dimensional Yukawa potential and proves radial uniqueness with prescribed flux and decay. This still leaves the nonlinear problem open within Atlas.

| Field | Rule |
|---|---|
| `status = "imported-improved"` | Retain `from` and active upstream proofs, keeping the original library, version and numbering. |
| `coverage` | `partial` or `full` for the combined stated scope, judged against the scope the original entry states. Human review is recorded separately. |
| `extensions` | A nonempty, distinct subset of `crosslist` identifying active `direct` or `derived` Atlas proofs. Select only substantive added proofs; ordinary links, compatibility fixes and wrappers do not count. |
| `by` | Credit the local proof on its owning `proved` entry. The model credit does not replace the upstream authors. |

An extension is counted once under its own proposition ID, even when several entries cite it. It creates no implicit prerequisite edge. The README counts extended imports within all imports and reports distinct extension IDs separately.

## Statements with local extensions

`imported-statement-extended` retains the upstream declarations and their sources.
Its `extensions` identify separately owned local proofs of additional results.
The category does not establish the upstream conjecture. Record `coverage` as
`partial` unless the stated scope has actually been proved. The local owner
records its model in `by` and is checked by the comparator.

## Local declarations

The folio credits each source separately: local proofs, upstream libraries and port fixes.

| Example | Credit |
|---|---|
| Local declaration | Proved by GPT-6.2 Sol medium |
| Upstream source | Imported from lean_dft |
| Ported file | Imported from PhotoLean and fixed by Claude Opus 5.5 medium |

Proof authors are restricted to Claude Opus 5.5 medium and GPT-6.2 Sol medium. Other models may contribute non-proof code. Existing proof records outside this policy remain accurately attributed until an independent replacement passes verification.

`by` identifies the local proof author. Historical Claude Opus 5.5 credits use the project's “medium” label by convention. Older records do not always preserve the effort setting. [Port credits](../catalog/ports/fixes.toml) map exact vendor-relative paths to `fixed_by`; a file known to be changed whose fixing model cannot be confirmed is recorded as `unknown`. Check each library's PORTING.md for what changed. A fix may affect only compatibility elsewhere in that file, so a changed file does not mean every theorem in it was modified. An absent credit does not establish byte identity. Claims, re-verification and human review do not change authorship credit.

| Catalogue field | Meaning |
|---|---|
| `status = "proved"` | A local proof declaration, including wrappers. It may call the same result already proved upstream. |
| `contribution = "direct"` | A direct proof developed here, without a claim to mathematical priority. |
| `derived` | Derives a further result from earlier formalizations. |
| `wrapper` | Restates or adapts an existing proof, converting definitions, interfaces or wording. |
| `prior-project` | Carries over a proof from earlier work. |

Record the attribution in `by` and the upstream entry in `from` where applicable. Missing contribution metadata is displayed as unclassified. Imported coverage can be complete for the stated scope, partial, or statement-only. A repository link alone conveys no evidence of a local build.

- [QM-02](../Coelestis/QuantumFoundations/Variational.lean) proves that two definitions of ground energy agree. The variational bound and attainment come from [FormalChem](../vendor/FormalChem/ChemPaperLib/QuantumChemistry/VariationalPrinciple.lean), specifically `rayleigh_ge_groundEnergy` and `groundEnergy_attained`.
- EM-02's proof, from MAS_QAS project E task T4, was previously held back (git `fa55326`) and has since been provisionally reinstated. Statement review and the sandboxed comparator remain pending.

Port credits are separate from local proof authorship. GPT-6.1 Sol medium adapted FermionicLean dependencies and GPT-6 Luna high adapted LocalityLean dependencies. The selected theorems retain their upstream attribution.

## File comparison

The reader shows a local copy and the pinned upstream link where both exist. The upstream [FormalChem tree](https://api.github.com/repos/FormalChem/FormalChem/git/trees/6a2891c97fc0e9b5d9a153b64e7c3cad4e5c516d?recursive=1) supplies the Git blob IDs in [formalchem-blobs.json](generated/formalchem-blobs.json). The exporter checks each local Lean file against its path and exact bytes. When updating the pin, refresh the manifest from the complete, untruncated tree and review [porting notes](../vendor/FormalChem/PORTING.md). The reader lists each file separately for a multi-file source.

“Unchanged copy” means only that the local Lean file is byte-identical to the pinned upstream content. A directory source in which any file changed is marked “Locally modified”, and the state of each file can be viewed in the listing. A file that could not be compared is marked as pending. Libraries with only an upstream link (such as lean_dft) do not count as locally archived. See [import notes](imports.md).

## Suggested Zenodo release

1. Freeze a reviewed revision. Include the Lean sources, reviewed statements, tests, catalogue and bibliography, scripts, `lean-toolchain`, Lake configuration and `lake-manifest.json`. Record the exact commit and which checks passed.
2. Keep vendored code under its original path, with its licences, notices, citations and modification history. Include the file comparison manifest. List link-only dependencies by repository and commit. Do not count third-party proofs as new results of this project.
3. Regenerate the star map and source reader together. Include the map as a companion to the Lean sources. The browser bundle alone cannot rebuild the project. Before release, recheck the build, statement tests and comparator in a clean environment, and record dependencies that still need network access.
4. Use [Zenodo versions](https://help.zenodo.org/docs/deposit/manage-versions/) for successive snapshots. Cite the specific version DOI with the theorem ID, Lean declaration and source path. Publish later updates as new versions.

## Linux sandbox receipts

The versioned [verification ledger](../catalog/verification/linux.json) associates
each theory ID with the exact Lean modules and declarations checked by Lake.
Keep the original JSON receipts in private storage under `build/verification/`.
Only import receipts collected from trusted Linux runners. A checksum links
the public record to the original bytes, but cannot authenticate a runner.

Run `python3 scripts/sandbox_receipts.py <accepted-receipt.json> ...` with the
selected receipts. Then run `python3 scripts/export_sky.py` and include the
ledger and regenerated site data with the proofs in Git. Running the importer
without arguments checks the ledger offline. The lightweight checks also run
this validation. Neither operation runs Lean.

The public record retains the input bundle and receipt hashes, direct source
and configuration hashes, permitted axioms, declaration names, UTC timestamp,
sandbox flag, comparator steps and default kernel verdict. It omits build logs,
account information and job paths. A changed proof, statement, target list,
toolchain or `lake-manifest.json` invalidates the match. `lakefile.toml` is
recorded but not compared, because it lists every library and changes whenever
an unrelated module is added. A change to a transitive dependency
requires a new run to claim verification of the new bundle. This historical
record does not confer human scientific review or replace the CI admission gate.
