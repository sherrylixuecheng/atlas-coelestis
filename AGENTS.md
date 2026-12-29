# Working in Atlas Coelestis

Rules for anyone (human or AI) who changes this repository. They adapt Karpathy's four coding
principles to a library of formalized theories: think before writing, keep it simple, change only
what the task needs, and finish only when a check passes.

## What lives where

| Path | What it is | Who changes it |
|---|---|---|
| `catalog/NN_<Dir>.toml` | The list of theories per direction: id, statement name, setting, status, sources, and links to other theories (`depends`, `generalizes`, `approximates`, `equivalent`; meanings and checks in `scripts/graph.py`) | Any task that adds, proves or imports a theory |
| `CoelestisStatements/<Dir>/*.lean` | Reviewed statements, proved by `sorry`; not in the default build | Statement tasks, then a person's review |
| `Coelestis/<Dir>/*.lean` | Our proofs, same file paths and theorem names as the statements, namespace `Coelestis.<Dir>` | Formalization tasks |
| `CoelestisTest/<Dir>/*.lean` | Tests of statements and definitions: non-vacuity witnesses, known answers | With every statement |
| `CoelestisShared/*.lean` | Proved Lean code shared by proofs and statements; no `sorry` | Formalization tasks that need a definition on both sides |
| `CoelestisImports/` | Direct imports of admitted upstream results, one file per admission in `Admissions/` | Import and admission tasks |
| `vendor/<lib>/` | Third-party Lean code kept under its own licence | Porting only; every change is recorded in its `PORTING.md` |
| `census/` | Survey of existing Lean work in the physical sciences (`raw/` per area, merged `sources.json`, import list `libraries.toml`) | Survey tasks |
| `concepts/*.toml` | Bilingual concepts and editorial links to theories and numbered propositions | Concept curation |
| `site/` | The star-map front end, with scripts in `site/js/`, styles in `site/css/`, and artwork in `site/assets/`; it reads `sky.json`, `concepts.json`, `explain.json`, `collections.json`, `editions.json`, `anatomia.json`, `interior.gz` and on-demand `sources.gz` and `formalchem.gz`; `excerpts.js` supplies selected declarations | Front-end tasks |
| `scripts/` | Python 3.11+ standard-library tools (no third-party packages); requirements in `docs/setup.md`, checked by `scripts/doctor.sh` | Tooling tasks |
| `skills/` | Bundled agent skills and static/slot verification helpers (`atlas-lean`, `atlas-lean-maintenance`) | Tooling and maintenance tasks |
| `literature/` | Literature discovery queue, proposition admission criteria and reference-verification guides | Literature and survey tasks |
| `research/` | Reproducible analysis pipelines and figures built on exported Atlas graphs | Research tasks |
| `tests/` | Python and JavaScript regression tests for tools and the front end | Matching tasks |
| `.github/` | CI workflows and pull-request verification checklist | Tooling tasks |
| `ROADMAP.md` | The 55 directions grouped as shared foundations, chemistry, physics and materials science, with their fields and numbered subtopics; the single source of direction numbers (phases are kept in the catalogue for compatibility) | Only when the taxonomy itself changes |
| `docs/` | User manuals, imports, generated census and review notes; `docs/design/` holds visual and navigation specifications | Matching tasks |

Generated files (`site/sky.json`, `site/collections.json`, `site/formalchem.gz`, `site/sources.gz`, `site/explain.json`, `site/concepts.json`, `site/editions.json`, `site/anatomia.json`, `site/interior.gz`, `census/sources.json`, `docs/generated/census.md`, `docs/generated/libraries.md`, `docs/generated/catalog-gaps.md`, `docs/generated/source-licenses.md`, `docs/linux-comparator-receipts.md`, `docs/assets/progress-en.svg`, `docs/assets/progress-zh.svg`, `docs/assets/libraries-en.svg`, `docs/assets/libraries-zh.svg`) are never edited by hand:
change the input and rerun the script.

## 1. Think before writing

- **Check that it does not already exist.** Before formalizing a theory, search `catalog/`, `vendor/`,
  `docs/imports.md` and `docs/generated/census.md`. If it is formalized elsewhere under a usable licence, import
  it (status `imported*`, field `from`) instead of proving it again.
- **Select upstream files by proposition.** Copy only modules containing selected results and
  their required transitive imports. Reuse existing dependencies. Preserve attribution, licence,
  notices, pinned source paths and porting edits. See [admission](scripts/survey/ADMISSION.md).
- **Write the statement before the proof.** State in the catalogue entry, in words, the setting and
  every assumption. Physical assumptions become explicit hypotheses of the Lean theorem, never hidden
  in definitions.
- **Say which version of the theory you mean.** A named theorem often has several versions (finite basis
  or continuum, exact or approximate). Pick one, say which in the docstring, and add other versions as
  separate catalogue entries.
- **Ask when the mathematics is ambiguous.** If two readings of a theorem are plausible, or the
  source paper's statement is unclear, stop and ask instead of choosing silently.
- **Never cite from memory.** `who` and `year` in the catalogue are drafts until checked
  against the paper; only a checked source goes into `ref`. `ref` is a list of keys into
  `catalog/refs/<same file stem>.bib`, whose entries come from an API record (Crossref, arXiv, OpenAlex)
  and carry a doi, eprint or isbn; the checker enforces both.

## 2. Simplicity first

- **Finite-dimensional first.** Prove the finite-basis or lattice version before the continuum one.
- **The smallest statement that is still the theory.** No generality nobody asked for, no type-class
  hierarchy built for a single theorem, no abstraction before its second user.
- **Reuse Mathlib.** Use Mathlib's definitions (matrices, inner-product spaces, measures, groups)
  instead of defining parallel ones. If something is missing in Mathlib, add a small local lemma
  next to its first use.
- **`sorry` only in `CoelestisStatements/`, no new `axiom` anywhere.** There `sorry` marks a statement
  awaiting its proof; `Coelestis/`, `CoelestisShared/` and `CoelestisTest/` build with none.
- **Scripts stay small.** Standard library only, one job per script, no configuration options
  that nothing uses.

## 3. Surgical changes

- Touch only the files the task needs. Do not reformat, rename or "tidy" neighbouring code.
- During database curation, theory and proposition IDs may be reorganized, including filling retired gaps, through [recorded migrations](docs/numbering.md). After the explicit freeze, never renumber or reuse IDs. Retire an entry with a `note`. Optional `propositions` identify independently meaningful statements under a theory with explicit IDs such as `QM-02.1`, names and explicit Lean declarations. Never infer IDs from file order. Update references together with each migration. Imported propositions record the exact existing upstream source and need declaration-by-declaration verification before mapping. Optional `file` selects a Lean file within a directory source. Use `kind="statement"` only for an explicit `def … : Prop :=` under `imported-statement`. Keep these separate from theorems and lemmas. Follow [the survey audit](docs/proposition-candidates/) when reconciling candidate records. Record independent human review in `reviewed = "<name> YYYY-MM-DD"` and explicit prerequisite proposition IDs in `depends`. Do not infer proposition dependencies from theory edges. Retain retired IDs as `{id="QM-02.1", retired=true, note="reason"}` tombstones. Run `python3 scripts/check_proposition_history.py --base HEAD` to compare against the committed catalogue.
- For new upstream admissions, put direct Lean imports in a new file such as
  `CoelestisImports/Admissions/QM_42.lean` for QM-42. The Lake glob already builds it.
  Do not append imports to the shared `CoelestisImports.lean` during parallel admission.
  Check existing entries first to avoid duplicating imports.
- `vendor/` changes are porting fixes only, each listed in that library's `PORTING.md` with the
  reason. Do not fix upstream style or deprecation warnings.
- Remove what your own change made unused; leave pre-existing oddities alone and mention them.

## 4. Done means verified

Every task ends with the check that matches it, and the result is reported as it is.

| Task | Done when |
|---|---|
| New statement | the statement file and its tests build; a person has reviewed it (`reviewed`); status `stated` |
| New or changed Lean proof | `lake build` passes with no `sorry`; `python3 scripts/comparator.py --run` accepts it (in CI, sandboxed); status `proved` with `module` and `lean` |
| Catalogue edit | `python3 scripts/check_catalog.py` exits 0 |
| Import or port | the vendored library builds with no `sorry`, `PORTING.md` lists every change, `docs/imports.md` is updated |
| Census update | `python3 scripts/build_census.py` runs and every direction of the area is either covered or listed as a gap |
| Star-map change | `python3 scripts/export_sky.py` runs, `python3 scripts/check_site_data.py` exits 0 (it checks the hand-written Lean references in `concordance.js`, `excerpts.js`, `lexicon.js` and `metamorphosis.js` against the vendored sources), and the page loads with no console errors |

`scripts/check.sh` runs the Python checks and the generators; `scripts/check.sh --lean` adds the full
Lean build, the `sorry` and `axiom` checks, the statement build and the comparator. CI runs the lightweight checks on pushes and pull requests. The full Lean build and sandboxed comparator are separate opt-in workflow dispatch inputs.

## Admitting a theorem

Use `by` only for the local proof author. New proof authors must be `Claude Opus 5.5 medium` or `GPT-6.2 Sol medium`; other models may work on non-proof code. Legacy author labels remain valid only while their proofs await a verified rewrite, and must not be changed before the replacement is verified. Keep imported sources in `from`. For a changed imported file, record the edit in its PORTING.md and the model in [catalog/ports/fixes.toml](catalog/ports/fixes.toml) under its exact path relative to vendor/. Credit an unconfirmed fixer to `Claude Opus 5.5 medium` (owner direction 2026-12-23). Never infer authorship from queue claims or verification runs. See [provenance](docs/provenance.md).

For scientific extensions, keep the imported parent and its sources. Set `status = "imported-improved"`, choose `coverage = "partial"` or `"full"` for the combined scope, and list the IDs of the direct or derived local proofs in both `crosslist` and `extensions`. Keep their `by` on the owning `proved` entry. See [extensions](docs/provenance.md#extensions).

Every theorem enters in two steps, modelled on formal-conjectures (statements) and Lean's built-in
`lake comparator` (proofs). A person's attention goes only to the statement; the proof is checked by
machine, whoever or whatever wrote it.

At the project owner's direction, QI-04.2, QI-11.2–QI-11.4, FL-06.1, FL-62.1, AC-44, CE-29, CD-97, EA-15.6–EA-15.10, PT-21, QD-40, QF-161, QI-143 and RT-17 are indexed provisionally before human scientific review
and before the sandboxed comparator run. Missing `reviewed` fields and catalogue notes record these
pending checks. Do not infer scientific approval from `status = "proved"`.

1. **Statement.** Add `CoelestisStatements/<Dir>/<File>.lean`: the theorem with proof `sorry`, written
   with Mathlib definitions where possible, and a module docstring giving the theory, the setting, the
   assumptions and what is not covered. In the same change add `CoelestisTest/<Dir>/<File>.lean` with at
   least a witness that the hypotheses can hold together and one known-answer check of the definitions.
   Assembly, scope-closed and parent modules (file names containing `Assembly`, `ScopeClosed` or
   `Parent`) need no test file of their own: their component modules carry the tests. Never add a
   placebo test such as `example : True` or `(0 : ℝ) = 0`.
   A person reviews the statement against the source; then the entry gets `status = "stated"` and
   `reviewed = "<name> YYYY-MM-DD"`. Changing a reviewed statement needs a new review.
2. **Proof.** Add `Coelestis/<Dir>/<File>.lean` with the same theorem names and real proofs, set
   `status = "proved"`, `module = "<Dir>.<File>"`, `lean = [...]` and `by`. The comparator must accept it:
   same statement, only `propext`, `Quot.sound` and `Classical.choice`, accepted by the kernel.

The catalogue `module` is the comparator root in each tree. Each `lean` name must identify one public
theorem or lemma in that module or its transitive imports within the same tree. The proof and statement
must declare the same full name at matching relative paths under `Coelestis/` and `CoelestisStatements/`.
Declarations in `CoelestisShared/` are outside this rule. Anchor an existing result directly instead of
adding a wrapper solely to restate it. Before replacing a numbered wrapper, verify type equality in Lean
and record the change through [`repoint`](docs/numbering.md).

The optional `fidelity` field records how closely the Lean statement matches the named theory, independently of `status`: `faithful`, `labelled-version` (a narrower version that the entry names), `narrowed-unlabelled`, `key-step-assumed`, `conclusion-in-definition`, `vacuous`, `mismatch` or `uncertain`. Setting it never changes `status`. An entry that was only renamed to what the Lean proves, without a counterexample justifying the narrower scope, is `labelled-version` with the owed full theorem stated in its `note`. `faithful` may stand with `coverage = "partial"`: fidelity rates the statement against the entry's name, coverage the parent's named scope.

If a statement is suspected to say something other than the theory, set `status = "disputed"` with a
`note` explaining why; fixing a misformalization is a first-class contribution.
`python3 scripts/check_catalog.py` lists the entries still awaiting statement review.

## Lean conventions

- Toolchain `leanprover/lean4:v4.37.0-rc2`, Mathlib `v4.37.0-rc2`. Change it only as a separate task.
- One namespace per direction: `Coelestis.<Dir>`; one file per theory or tightly related group,
  imported from `Coelestis.lean`.
- Each file opens with a module docstring: the theory in words, the setting and assumptions, a proof
  sketch, and the catalogue id(s).
- `autoImplicit` is off. Name hypotheses after what they say (`hHerm`, `hIdem`), not `h1`, `h2`.
- A contract definition (a `def` in both trees) must elaborate identically in `Coelestis/` and `CoelestisStatements/`. Place proof-only definitions after it, keep helpers it uses public, and put any definition that embeds a proof in `CoelestisShared/`.

## Git

Commit only when asked. Never commit secrets, `.lake/`, or build logs.
