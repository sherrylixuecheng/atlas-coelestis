# Contributing to Atlas Coelestis

[中文](docs/guides/CONTRIBUTING.zh-CN.md) · [Documentation index](docs/README.md)

An atlas grows as people read, question, and trace connections together. You do not need to write Lean to make a lasting contribution here: spotting an unstated physical assumption, checking a theorem against its original paper, sharpening a bilingual explanation, or refining accessibility on the star chart all make the record clearer and easier to verify.

In natural philosophy, boundaries matter as much as proofs. Finding a missing hypothesis—or showing that a formal statement says slightly less (or more) than the physical theory intends—is a first-class contribution.

## Four doorways in

- **Science and education** — Examine whether a formal statement faithfully captures its physical setting, audit a citation against the original paper, refine a bilingual explanation in `catalog/explain/`, or supply an illuminating example or counterexample. Keep three layers distinct: a general textbook narrative, a specific finite or conditional model, and an open scientific question.
- **Formalization** — Before writing new Lean code, check the [catalogue](catalog/), [library survey](docs/generated/census.md), [import notes](docs/imports.md), and `vendor/`. Where a result already exists under a compatible licence, credit and reuse it rather than proving it anew. To find theories whose prerequisites are already in place, run `python3 scripts/graph.py ready`.
- **Knowledge graph** — Verify a declaration path or propose a well-documented relation (`depends`, `generalizes`, `approximates`, `equivalent`) between theories or numbered propositions. Shared subject matter alone does not establish a formal proof dependency.
- **Web, design, and documentation** — Improve navigation, keyboard and screen-reader accessibility, visual fidelity, translations, or reader onboarding. Start with the [visual design system](docs/design/visual-design-system.md) and the [site guide](site/README.md).

Start with the [bilingual guide to the atlas-lean Agent Skill](skills/atlas-lean/README.md) to read a pair of Lean statements and run a static check before building. The [skill instructions](skills/atlas-lean/SKILL.md) cover coordinated builds and registration.

For substantial work, open an issue or discussion first so contributors can coordinate scope. Small fixes are welcome directly as a pull request—and draft pull requests are encouraged whenever early feedback would help. In every pull request, state the problem, what changed, which checks you ran (and which remain pending), and link the relevant catalogue ID or source paper.

For recurring discovery of public Lean work in the physical sciences, see the
[GitHub sweep](scripts/survey/README-sweep.md) and [monitor](scripts/survey/README-sweep.md#release-monitor).
The monitor flags changes for review, `--refresh` updates local reports offline,
and `--full` runs a new public survey. No schedule is installed. Follow the
[admission guide](scripts/survey/ADMISSION.md) to inspect selected declarations,
verify them and explicitly apply an import. Scientific review remains separate. Use the survey’s `screen.csv` to locate repositories, then select declarations from their Lean sources. Compare the pinned source’s hypotheses, conclusion and scope against existing catalogue results, then confirm reuse permission before preparing and verifying an import.

## Extending proofs and submitting counterexamples

See the [current tasks in Chinese](docs/zhilong-partial-counterexamples.md). Check the live catalogue and coordinate overlapping work before following the [maintenance guide](skills/atlas-lean-maintenance/SKILL.md). The build pause in the handoff applies only to that batch.

- For a `proved-partial` parent, list the covered propositions, the missing implication and the assumptions still needed. For upstream proofs, record repository, revision, licence, declaration and verification status. Adding a child does not establish full coverage.
- For `key-step-assumed`, identify the hypothesis to remove and derive it from more basic conditions. Keep a narrower special case as a separate statement.
- For a counterexample, state the exact claim, exhibit the witness, verify all remaining premises and prove the conclusion fails. If you removed a hypothesis, say explicitly that the original theorem survives. Numerical experiments can guide this search.
- Use `ref_roles` to record the role, locator and scope of a source. Limit the link to specific propositions where appropriate. Background citations alone do not establish a derivation.

## Scientific and Lean standards

1. **Name the exact version.** Spell out the mathematical setting, definitions, explicit physical hypotheses, conclusion, and what remains outside the scope. Every citation in `ref` must point to a verified record in `catalog/refs/` (checked via DOI, arXiv, or ISBN); never cite from memory.
2. **Separate statement, test, and proof.**
   - Place the formal statement in `CoelestisStatements/`, where `sorry` is permitted solely as a placeholder awaiting proof.
   - Add at least one non-vacuity witness (showing the hypotheses can hold simultaneously) and one known-answer check in `CoelestisTest/`. Assembly, scope-closed and parent modules (file names containing `Assembly`, `ScopeClosed` or `Parent`) need no test file of their own; never add a placebo test such as `example : True` or `(0 : ℝ) = 0`.
   - Place the complete proof in the matching `Coelestis/` module and wire imports through the root `.lean` files. No new `axiom` declarations are permitted anywhere.
3. **Preserve provenance and track ID changes.** Record `by`, `contribution`, and external `from` references accurately. Under [AGENTS.md](AGENTS.md), new local proof authors must be `Claude Opus 5.5 medium` or `GPT-6.2 Sol medium`. Confirm the actual writer and effort, preserve existing credits and never infer authorship from claims or verification runs. During curation, [recorded migrations](docs/numbering.md) may renumber theories and propositions or fill retired gaps. IDs become permanent at the explicit freeze. Retire obsolete IDs with an explicit tombstone, and record a proposition-level `depends` link only when the proof genuinely relies on it.
4. **Keep machine verification and human review distinct.** Lean’s kernel certifies that a proof establishes the written formal statement; whether that statement faithfully represents the physical theory requires independent human review against the literature, recorded separately in `reviewed`. Never infer scientific approval from `status = "proved"`, a passing local build, or an AI working note. State conditional or restricted scope explicitly.

See [AGENTS.md](AGENTS.md) for admission rules and provisional indexing notes. When porting third-party Lean libraries into `vendor/`, preserve upstream licences and attribution notices intact, and log every porting adjustment in that library’s `PORTING.md` (see [imports](docs/imports.md) and [provenance](docs/provenance.md)).

## Verify what you changed

Use Python 3.11+ and the pinned Lean toolchain described in [setup](docs/setup.md). Run the checks that match your change from the repository root, and report honestly both what passed locally and what still awaits CI or Linux sandboxing:

`scripts/check.sh` regenerates tracked site, census, and progress files. Run it only when you can inspect and preserve the resulting diff, especially in a shared worktree. A local build or `--no-sandbox` comparator run does not establish Linux sandbox admission or human scientific review.

```bash
python3 scripts/check_catalog.py
python3 scripts/check_proposition_history.py --base HEAD
bash scripts/check.sh
python3 scripts/export_editions.py
```

Use a full Git history for the editions export. Bibliography edits can affect both READMEs, site data and collections. Inspect and commit the corresponding generated changes, then rerun the generators to check for drift. Pushes to main run lightweight CI. The full Lean build and sandboxed comparator require separate workflow inputs.

| Change | Required checks and notes |
|---|---|
| Catalogue, explanations, or bibliography | `python3 scripts/check_catalog.py` and `python3 scripts/check_proposition_history.py --base HEAD`. `bash scripts/check.sh` also refreshes generated site data and docs—inspect the resulting `git diff`. |
| Lean statements, tests, or proofs | Build the affected `CoelestisStatements/`, `CoelestisTest/`, and `Coelestis/` modules, then run `python3 scripts/comparator.py --run <ID>` in a Linux environment with `bubblewrap`. On macOS, `--no-sandbox` is helpful during development, but does not count as final sandboxed admission. `bash scripts/check.sh --lean` runs the full Lean build and comparator suite (read [setup](docs/setup.md) first). |
| Star-map front end (`site/`) | Run `python3 scripts/export_sky.py` and `python3 scripts/check_site_data.py`, then open the page locally to verify layout, keyboard/touch interaction, and zero browser console errors. |

**Housekeeping rules:**
- Never hand-edit generated files (`site/*.json`, `site/*.gz`, `docs/generated/census.md`, `docs/generated/libraries.md`, `comparator/*.json`); edit their source inputs and rerun the generator.
- Proof-interior snapshot generation can be heavy—coordinate with parallel ongoing work rather than overwriting someone else’s snapshot.
- Never commit local working notes, secrets, `.lake/`, or build logs.
- Check with a maintainer before altering the 55-direction taxonomy (`ROADMAP.md`) or bumping a vendored library’s upstream revision.

## Working together

Review with precision and generosity: question the hypothesis, the model, or the proof step—never the person. Respect work in progress, surface uncertainties early, and label unverified drafts clearly so others can build on them safely. Above all, we welcome the reader who pauses at a familiar derivation and leaves a note in the margin: *one more assumption is needed here.*
