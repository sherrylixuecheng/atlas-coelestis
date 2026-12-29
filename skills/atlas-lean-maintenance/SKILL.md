---
name: atlas-lean-maintenance
description: 维护 Atlas Coelestis 的 Lean 证明库，审查科学范围、证明复用、理论联系、升级风险与专家复核优先级。 Audit existing Atlas Lean proofs, identify duplication and missing scientific links, assess migration impact and prepare evidence for human review. Use atlas-lean for writing, building or admitting proofs.
---

# Maintaining the Atlas proof library

Work from the user's Atlas checkout. Read its AGENTS.md and check Git status, current toolchain and concurrent work. Default to a read-only audit. Respect any narrower scope, including a single proposition. Keep pending drafts and published evidence separate. Never edit source, claims, ratings, receipts, generated files or author credits during an audit.

## Establish the evidence

For a library-wide review, run the bundled Python 3.11 helper from the repository root. Use the installed script's absolute path if the checkout lacks this skill.

```sh
python3 scripts/audit_module_mapping.py
python3 -B skills/atlas-lean-maintenance/scripts/audit.py --rev HEAD
python3 -B skills/atlas-lean-maintenance/scripts/audit.py --worktree
```

`audit_module_mapping.py` lists tracked `Coelestis/` modules lacking a catalogue anchor and separates support modules transitively imported by a catalogued entry from unreferenced orphans (pass `--worktree` to include untracked drafts). The `audit.py --rev HEAD` command pins a commit; `--worktree` observes live files, including new catalogue files. Report them separately. For a requested release use its exact revision. Use --top N to vary the shortlist. Exit 2 for a snapshot mismatch means the graph cannot support current counts. Inspect changed declarations first. Do not regenerate a snapshot or substitute release counts for live ones. Matching roots cannot detect a changed proof body with the same name. Check the relevant Git diff and snapshot provenance before relying on an edge.

## Online Lean formalization audit

Before proposing a new proof for any `proved-partial` entry, search the local vendor tree and current public Lean repositories. Search exact declaration names, module names and normalized theorem shapes. Record the repository URL, pinned commit or tag, license, exact declaration, hypotheses, conclusion and proof status. Match quantifiers, domains, dimensions, units, signs, limits, boundary conditions and physical inputs. A paper citation, similar name or unproved statement does not establish reusable proof coverage.

For an audit of all `proved-partial` entries, enumerate the live catalogue and report the population. Inspect `from`, `draft_modules`, crosslists and local modules. Prioritize owner-selected entries, beginning with QI-125 and SS-11 when requested. Import only the smallest verified closure and preserve source and license. Keep the parent partial while any scope remains open.

When no exact reusable proof exists, hand the explicit remaining implication to the selected proof writer. If GPT-6.2 Sol medium is requested, use that exact model and effort. Keep audit evidence separate from proof-writer attribution.

## Five maintenance questions

1. **Scientific fidelity.** Follow the numbered proposition to the declaration, underlying definitions, tests and exact cited passage. For an import use its pinned source and porting notes. Compare quantifiers, domains, dimensions, units, signs, limits, boundary conditions and model inputs. Identify what follows and what was assumed. Look for vacuous hypotheses, a conclusion hidden in a definition, or a finite example carrying a general title. Seek a nontrivial witness and a known limiting case. If evidence is absent, mark the gap. Never infer scientific accuracy from compilation or a title rating.
2. **Reuse.** Start with high-use declarations or repeated constructions. Search local and vendored declarations and Mathlib. Compare types after spelling out conversions and normalization. Distinguish identical results, special cases, stronger hypotheses, independent derivations and genuinely different physics. Give a concrete pair and the missing implication before proposing consolidation. Preserve independent tests and source credit.
3. **Connections.** Trace a candidate edge from citing declaration to cited declaration through the Lean source. Inspect unnumbered intermediates and truncated nodes before calling a result isolated. Keep direct references, explicit proposition prerequisites, theory relations and bibliographic links separate. A proposed scientific connection needs a mapping of assumptions and conclusions, with both IDs. Never manufacture links to increase density.
4. **Maintenance cost.** For a change or upgrade, identify affected modules, reverse imports, shared definitions, tests, porting changes and snapshot consumers. Check lean-toolchain and lake-manifest.json against the baseline. Name the smallest targets to retest and any remaining coverage gaps. Reference counts measure exposure only. Avoid mass rewriting or changing pins during review.
5. **Human audit.** Prioritize a concrete mismatch or circular argument before high reuse. Then consider conditional results, changes to reviewed statements and samples from low-connectivity areas. If local docs/proposition-review records exist, match ID, Lean name, current title and evidence line to the selected revision. A current title equal to suggested_name is an adopted correction. Treat stale records as unresolved and missing local files as unknown. Keep human review, AI pre-review, compilation, comparator receipts and imported provenance distinct. Never set reviewed.

## Decide on helper reuse and visibility

Inspect actual calls in proofs and tests, attributes such as simp and instances, and the
statement's scientific meaning. Search local, vendored and Mathlib declarations for
equivalent coverage before proposing numbering. A short single-use step belongs in
`have` or `calc`; a long or locally repeated argument may be a private lemma.
Preserve public declarations used across modules. Assess standalone scientific merit
regardless of caller count. Propose deletion only after proving coverage and checking
that no direct, indirect, test or attribute dependencies remain. Record evidence and
uncertainty; never automatically change visibility, numbering or source.

## Audit numbering and scientific coverage

For each parent, map the source's named claims and equation numbers to the actual Lean
declarations. Identify the best lead theorem, missing claims, and families that share a
scientific result. Report the number of active IDs separately from distinct covered claims.
For each family, distinguish source results, standard proof steps, formalization support,
local extensions or corrections, and contradictions. Absence from the cited source alone
cannot establish research novelty. Check the source's parameter restrictions and label
derived variants by the equations and assumptions they actually use.

Propose retention, relabeling, crosslisting or retirement per ID, with the surviving ID
or precise reason and inbound references. Compare hypotheses and conclusions before calling
a special case redundant. Keep audits read-only and require approval for migrations or
retirement. See [numbering and scientific coverage](../../docs/numbering.md#numbering-and-scientific-coverage).

## Deliver the review

For each finding give revision, ID, source location, actual claim, supporting passage or missing evidence, impact, confidence and next check. State the population and sample examined. Give an expert a precise question they can decide. Use P0 for demonstrated scientific misstatements or invalid evidence, P1 for unresolved scope, reuse and dependency questions, P2 for maintainability improvements. Label a stale graph as a data issue. Keep reports in chat unless a file is requested, then prefer ignored build/ for working notes.

For authorized repairs, consult skills/atlas-lean/SKILL.md in the checkout and follow its writer, build-slot and verification rules. Preserve IDs and statement contracts. Escalate ambiguous mathematics for clarification. Recheck only the relevant evidence and distinguish completed checks from deferred ones. No commit, publication or toolchain migration is implied.

## Stalled proofs and retirement · 证明卡住与退役

Before searching for a counterexample, [confirm the exact claim and its evidence](../atlas-lean/reference/scientific-scope.md).
For a stalled assembly, trace the definitions and conventions across the join. Record whether
the source theorem applies, needs a translation or leaves a specific implication unresolved.
Then follow [Atlas Lean](../atlas-lean/SKILL.md#when-a-proof-will-not-close--先核实命题再检验边界)
to test that implication. A failed proof attempt alone never justifies narrowing or retirement.

Retire only with owner approval and after checking inbound links (depends, crosslist,
extensions, theory relations, Lean importers, site and concept references). Report the exact
claim refuted and the witness. Update the entry's `note` only when authorized. A false statement
with a counterexample is `disputed` or corrected as the owner decides (narrowing is not the
default); a hollow one is retired or demoted.
- An unreferenced entry with zero scientific content can use `drop` during curation after
  approval. Use a tombstone for a substantive claim, including a superseded or incorrect one.
- A named canonical theory whose proof is hollow: demote to `status = "todo"`, turn its
  propositions into tombstones and say in the note what a real proof must derive. Retire it only
  if another entry duplicates it or an upgraded entry covers it.
- A wrong proposition of another author's module: retire the ID and re-expose the corrected
  result under a fresh ID; never change an existing ID's declaration.

## Compact the numbering · 删除墓碑并重新排号

Optional, and only while `stage = "curation"` in `catalog/retired/numbering.toml` and the owner
has approved this specific run. Never after the freeze.
1. Plan in build/: the full old → new map, sequential within each theory and direction, with the
   tombstones to delete. Show the owner the plan and its size before editing.
2. Append one migration batch to `numbering.toml` (`drop` for removed tombstones or entries,
   `moves` to close gaps, `reuse` for refilled slots; see `docs/numbering.md`).
3. In the same change update every reference: catalogue fields and notes, Lean docstring IDs in
   both trees, `docs/proposition-review` records and titles, hand-written site files
   (`concordance.js`, `excerpts.js`, `lexicon.js`, `metamorphosis.js`, `spatial-titles.js`),
   `catalog/explain/` file names, `concepts/*.toml` and docs. Never carry a review signature over
   to different content.
4. Run `check_proposition_history --base HEAD`, `check_catalog`, `check_proposition_review`,
   `check_site_data` and the unit tests, then the exporters. Ask before committing.

## Trace scientific premises before consolidating declarations

Treat the scientific role (general result, special case, shared lemma, local step)
separately from the scope and satisfiability of its assumptions. Before removing,
privatizing or folding a helper, check whether it supplies an input of a conditional
claim, even without existing callers. Record the target, exact hypothesis, source
declaration, parameter mapping, remaining conditions and an example or counterexample.
A shared file or a name match is only a search lead. Inspect both directions of use.
Never feed a downstream conclusion back as its own premise.

For an Atlas audit with a 302-format checklist and a candidate CSV, run
`python3.11 -B skills/atlas-lean-maintenance/scripts/premises.py CHECKLIST CANDIDATES`.
The local report groups related obligations for review, preserving every target.
Recheck current declarations when their locations change. A model input may stay
explicit. A witness for a special case does not discharge arbitrary parameters.
Separate incompatible assumptions from restricted models, trivial witnesses,
empty windows and missing constructions. Keep working notes in ignored build/.
Only add individually checked bilingual examples to site/js/kg-premises.js.
These are editorial notes, never compiled dependencies, verification or human sign-off.
