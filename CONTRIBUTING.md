# Contributing to Atlas Coelestis

[中文](docs/guides/CONTRIBUTING.zh-CN.md) · [Documentation index](docs/README.md)

You can contribute without writing Lean. Check a source, flag a missing assumption, improve an explanation or test accessibility.

## Four doorways in

- **Science and education** — Examine whether a formal statement faithfully captures its physical setting, audit a citation against the original paper, refine a bilingual explanation in `catalog/explain/`, or supply an illuminating example or counterexample. Keep three layers distinct: a general textbook narrative, a specific finite or conditional model, and an open scientific question.
- **Formalization** — Before writing new Lean code, check the [catalogue](catalog/), [library survey](docs/generated/census.md), [import notes](docs/imports.md), and `vendor/`. Where a result already exists under a compatible licence, credit and reuse it rather than proving it anew. To find theories whose prerequisites are already in place, run `python3 scripts/graph.py ready`.
- **Knowledge graph** — Verify a declaration path or propose a well-documented relation (`depends`, `generalizes`, `approximates`, `equivalent`) between theories or numbered propositions. Shared subject matter alone does not establish a formal proof dependency.
- **Web, design, and documentation** — Improve navigation, keyboard and screen-reader accessibility, visual fidelity, translations, or reader onboarding. Start with the [visual design system](docs/design/visual-design-system.md) and the [site guide](site/README.md).

Use the [bilingual guide](skills/atlas-lean/README.md) to compare statements and run a static check. See the [skill instructions](skills/atlas-lean/SKILL.md) for coordinated builds and registration.

Coordinate large changes in an issue or discussion. Send small fixes directly as pull requests or use a draft for early feedback. Include the problem, changes, completed and pending checks, and relevant catalogue ID or paper.

The [GitHub sweep](scripts/survey/README-sweep.md) supports offline updates (`--refresh`) and new searches (`--full`). The [monitor](scripts/survey/README-sweep.md#release-monitor) flags releases for review without installing a schedule. Use `screen.csv` to locate repositories. Check the pinned Lean declarations against existing results for assumptions, conclusions and scope. Confirm the licence, then follow the [admission guide](scripts/survey/ADMISSION.md) to verify and apply the import. Record scientific review separately.

## Extending proofs and submitting counterexamples

Before claiming work, check the [local backlog](docs/local-proof-backlog.md) and follow the [maintenance guide](skills/atlas-lean-maintenance/SKILL.md) to find existing results and coordinate overlapping work.

- For a `proved-partial` parent, list the covered propositions, the missing implication and the assumptions still needed. For upstream proofs, record repository, revision, licence, declaration and verification status. Adding a child does not establish full coverage.
- For `key-step-assumed`, identify the hypothesis to remove and derive it from more basic conditions. Keep a narrower special case as a separate statement.
- For a counterexample, state the exact claim, exhibit the witness, verify all remaining premises and prove the conclusion fails. If you removed a hypothesis, say explicitly that the original theorem survives. Numerical experiments can guide this search.
- Use `ref_roles` to record the role, locator and scope of a source. Limit the link to specific propositions where appropriate. Background citations alone do not establish a derivation.

## Scientific and Lean standards

1. **Name the exact version.** Spell out the mathematical setting, definitions, explicit physical hypotheses, conclusion, and what remains outside the scope. Every citation in `ref` must point to a verified record in `catalog/refs/` (checked via DOI, arXiv, or ISBN); never cite from memory.
2. **Separate statement, test, and proof.**
   - Place the formal statement in `CoelestisStatements/`, where `sorry` is permitted solely as a placeholder awaiting proof.
   - Add at least one non-vacuity witness (showing the hypotheses can hold simultaneously) and one known-answer check in `CoelestisTest/`. Assembly, scope-closed and parent modules (file names containing `Assembly`, `ScopeClosed` or `Parent`) need no test file of their own; never add a placebo test such as `example : True` or `(0 : ℝ) = 0`.
    - Place the complete proof in the matching `Coelestis/` module (shared definitions without `sorry` belong in `CoelestisShared/`) and wire imports through the root `.lean` files. No new `axiom` declarations are permitted anywhere.
3. **Preserve provenance and track ID changes.** Record `contribution` and external `from` references accurately. In the committed catalogue, `check_catalog.py` restricts `by` to registered verification-pipeline model labels (`Claude Opus 5.5 medium` or `GPT-6.2 Sol medium`; see [AGENTS.md](AGENTS.md#admitting-a-theorem)), preserving legacy credits and never inferring authorship from claims or verification runs. External contributors submitting human-written or AI-assisted proofs in a pull request should state authorship and any confirmed AI model/effort honestly in the PR description so maintainers can review and register attribution upon admission. During curation, [recorded migrations](docs/numbering.md) may renumber theories and propositions or fill retired gaps. IDs become permanent at the explicit freeze. Retire obsolete IDs with an explicit tombstone, and record a proposition-level `depends` link only when the proof genuinely relies on it.
4. **Keep machine verification and human review distinct.** Lean’s kernel certifies that a proof establishes the written formal statement; whether that statement faithfully represents the physical theory requires independent human review against the literature, recorded separately in `reviewed`. Never infer scientific approval from `status = "proved"`, a passing local build, or an AI working note. State conditional or restricted scope explicitly.

Full admission rules—including provisional indexing notes—are given in [AGENTS.md](AGENTS.md#admitting-a-theorem). When porting third-party Lean libraries into `vendor/`, preserve upstream licences and attribution notices intact, and log every porting adjustment in that library’s `PORTING.md` (see [imports](docs/imports.md) and [provenance](docs/provenance.md)).

## Verify what you changed

Follow [setup](docs/setup.md) for Python 3.11+ and the pinned Lean toolchain. Run the relevant checks below from the repository root. Report local, CI and Linux sandbox results separately. Run `scripts/check.sh` only when you can review and preserve changes to site, census and progress files.

Use a full Git history for `python3 scripts/export_editions.py`. Bibliography edits can affect both READMEs, site data and collections. Inspect and commit the corresponding generated changes, then rerun the generators to check for drift. Pushes to main run lightweight CI. The full Lean build and sandboxed comparator require separate workflow inputs.

| Change | Required checks and notes |
|---|---|
| Catalogue, explanations, or bibliography | `python3 scripts/check_catalog.py` and `python3 scripts/check_proposition_history.py --base HEAD`. `bash scripts/check.sh` also refreshes generated site data and docs—inspect the resulting `git diff`. |
| Lean statements, tests, or proofs | Build the affected `CoelestisStatements/`, `CoelestisTest/`, `Coelestis/`, and `CoelestisShared/` modules, then run `python3 scripts/comparator.py --run <ID>` in a Linux environment with `bubblewrap`. On macOS, `--no-sandbox` is helpful during development, but does not count as final sandboxed admission. `bash scripts/check.sh --lean` runs the full Lean build and comparator suite (read [setup](docs/setup.md) first). |
| Star-map front end (`site/`) | Run `python3 scripts/export_sky.py` and `python3 scripts/check_site_data.py`, then open the page locally to verify layout, keyboard/touch interaction, and zero browser console errors. |

**Housekeeping rules:**
- Never hand-edit generated files (`site/*.json`, `site/*.gz`, `census/sources.json`, `docs/generated/*.md`, `docs/linux-comparator-receipts.md`, `docs/assets/*.svg`); edit their source inputs and rerun the generator.
- Proof-interior snapshot generation can be heavy—coordinate with parallel ongoing work rather than overwriting someone else’s snapshot.
- Never commit local working notes, secrets, `.lake/`, or build logs.
- Check with a maintainer before altering the 55-direction taxonomy (`ROADMAP.md`) or bumping a vendored library’s upstream revision.

## Working together

Discuss specific assumptions, models and proof steps. Respect contributors and work in progress. Raise uncertainties early and label unverified drafts.
