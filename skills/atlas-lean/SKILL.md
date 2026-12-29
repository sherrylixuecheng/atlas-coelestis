---
name: atlas-lean
description: 物质科学 Lean 形式化、科学预审、排队构建与入库。 Write, verify and register Lean 4 / Mathlib proofs in the Atlas Coelestis repository. Use for any task here that writes or repairs a Lean file in Coelestis/, CoelestisStatements/ or CoelestisTest/, builds or checks a module, writes an assembly module over existing drafts, or registers, promotes or splits a catalogue entry. Covers the Lean build-slot runner, the verification gate (forbidden tokens, statement/proof signature match, axiom checks), proving practice for this Mathlib version, and the registration checklist.
---

# Atlas Coelestis: Lean work

`AGENTS.md` is the authority; this skill is the working procedure that has been settled on top of it.
Read the pinned toolchain and Mathlib revision in this checkout. Use Python 3.11.
Use only in the intended Atlas Coelestis checkout. In Codex and Claude, start at that repository
root, check `AGENTS.md`, `lean-toolchain` and the catalogue, then set `export ATLAS_ROOT="$PWD"`.
Set `S` to the absolute path of the `scripts` directory beside this SKILL.md.
For the repository copy, use `S="$ATLAS_ROOT/skills/atlas-lean/scripts"`. Never silently switch to the installation checkout.

## One writer configuration per proof task · 每个证明任务独立选定模型

Before writing Lean, identify the task by its ID and scope. For a new task use the user's
selection for that task or batch. Otherwise use the confirmed model and reasoning effort
selected at launch. If unclear, ask once before writing. Never inherit a previous task's choice.

- Record the exact pair in the task handoff, including when work pauses for a build.
  Use the existing local queue row when authorized, otherwise the conversation handoff.
  This records assignment only. On completion, identify the modules and declarations actually
  written, the confirmed runtime pair and the writing evidence in the handoff.
  `Task <ID + scope> | writer <model ID> | effort <level> | modules <paths> | next <step>`
- Keep this pair for all new statement, proof, helper, assembly and test modules, including
  repairs after review or build failures. On resume, recover the original pair before editing.
  A new session, worker, module or retry does not start a new task.
- Check the actual runtime selection before writing. For authorized delegation, pass **both**
  model and effort through the scheduler and confirm the selection. A prompt alone cannot
  select a model. A different coordinator may review, build or report diagnostics, but must
  route code changes back to the selected writer.
- If the pair is unavailable or cannot be confirmed, preserve progress and pause writing.
  Do not silently fall back. Change the pair only on explicit user instruction and preserve
  attribution for earlier work. Existing dependencies keep their original authors.

## Choose the task before starting

For library-wide maintenance, proof reuse, dependency analysis or expert review planning, use `skills/atlas-lean-maintenance/SKILL.md` in the Atlas checkout when present. Return here for authorized Lean changes.

- **P2 / read-only review** — follow [scientific scope](reference/scientific-scope.md).
  Read files only. No queue, catalogue, review, snapshot or generated-file edits.
- **Draft / centralized build queue** — if the owner defers builds, tell every worker. Do not start
  Lean, Lake, the comparator or a background waiter. After writing, run only
  `python3.11 -B "$S/verify_module.py" --static Dir/File`. Hand off ID, exact modules, dependencies,
  author evidence and unresolved risks as unbuilt. Preserve claims and status.
- **Build or repair** — check live queue, running targets and recent results first. Reuse an active
  run. Respect narrower requests (e.g. only missing targets, first error only, no edits).
  If waiting is undesirable, prefix the slot command with `ATLAS_NO_WAIT=1`. Exit 75 from
  the slot runner with “No Atlas slot available” means deferred, not a failed proof.
  For a single missing target use `"$S/lean_slot.sh" build CoelestisTest.Dir.File`.
  A root build can omit drafts and Statements. An existing .olean alone is insufficient evidence.
- **Admission** — separate authorization and checks below. Reverification alone never changes
  author attribution, pre-review notes, ratings or snapshots.

## Hard limits
- Slot requests are admitted in arrival order among tasks eligible for the available slot. A background-only request does not hold up a free foreground slot, and `ATLAS_NO_WAIT=1` does not join the waiting list or bypass it.
- **Builds only through `"$S/lean_slot.sh"`** (`lean <file>` or `build <Module> …`). The shared runner limits cooperating invocations, not Lake threads. Use one shared pool at `/tmp/atlas-slots`, with a cap of 5 jobs (3 under critical memory pressure). Foreground jobs try slots 1–4 first and can borrow idle slot 5 when there is no live background lease or pending reservation. An ordered background batch can hold its lease across successive verifier calls. A new reservation waits for any current slot occupant to finish. Existing cache-pool reservations count toward the same cap until their owners exit naturally. Do not bypass the shared directory. Each slot records its owner's PID; the runner itself reclaims a slot whose recorded process has exited. Never delete a slot by hand. Never run a bare whole-project `lake build`, `scripts/check.sh`,
  or the exporters (`export_sky.py`, `export_interior`, `export_anatomia`, `readme_progress`,
  `build_census.py`, `source_licenses.py`); the owner regenerates those.
- No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by` in `Coelestis/`, `CoelestisShared/` or `CoelestisTest/`.
  Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`.
- Assembly, scope-closed and parent modules (`Assembly`, `ScopeClosed`, `Parent` in the file name) need no
  test file of their own; a definitions-only module passes when statement and proof match and a test exists.
  Never add a placebo test such as `example : True` or `(0 : ℝ) = 0`.
- **Statements are a contract.** Never weaken, strengthen or reword a statement to make a proof go
  through; if the drafts prove less than the entry name, state exactly what they prove and report the
  gap. Changing a reviewed statement needs a new human review. Ambiguous mathematics: stop and ask.
- **Editing another author's file (owner rule 2026-12-25).** GPT-6.2 Sol and Claude Opus 5.5 files may
  be edited by either writer. Small edits (repairs, ordering, renames, added wrappers or a short new
  lemma) keep the original `by`. If the edit replaces the main argument or most of the proof, it is
  a rewrite: the editor becomes `by`. Say which in the report. Drafts of other running sessions
  still stay with them until they finish or the owner reassigns them.
- When no exact upstream proof exists, hand the explicit remaining gap to the selected writer. If GPT-6.2 Sol medium is requested, use that exact model and effort for new proof work. Preserve the audit as provenance.
- Downloads and clones of relevant upstream sources are allowed when needed. For admission, select only the necessary files and dependencies, pin the source, and preserve the licence, attribution and porting records. No git commits unless asked; never set `reviewed`.

## Workflow
1. **Audit online and local formalizations before proving.** Check `docs/proof-queue.local.md` for live claims and pending verification, including overlapping modules under other IDs. Search `catalog/`, `Coelestis/`, `vendor/`, `docs/generated/census.md`, `docs/imports.md` and current upstream Lean repositories for the entry,
   its `draft_modules`, crosslisted propositions and the theorems you can reuse. Read the entry `note`
   for the owner's chosen version (and any "Reading fixed by the project owner").
   Prefer an existing licensed result. Search exact declaration names and theorem shapes. Record the repository URL, pinned commit or tag, license, exact declaration, hypotheses, conclusion and proof status. Match quantifiers, domains, dimensions and physical assumptions before reuse. For a library-wide audit, inspect every `proved-partial` entry and prioritize owner-selected entries such as QI-125 and SS-11. For ports follow `scripts/survey/ADMISSION.md`, select just
   the required import closure, preserve source and licence, log edits in PORTING.md and fixes.toml.
2. **Confirm the claim before seeking counterexamples.** Follow [scientific scope](reference/scientific-scope.md)
   before writing, assigning a proof or assembling a parent. State the exact version, its positive
   evidence and any missing implication. Write the statement before the proof.
3. **Write three files** per [module template](reference/module-template.md). In build-enabled work,
   build imported drafts first. Report the first failing dependency with file, line and diagnostic.
4. **Prove** using the practices below. Run the routine import and split review below
   before verification or a queued static handoff. When builds are queued, stop at that handoff.
5. **Verify when authorized** with `python3.11 -B "$S/verify_module.py" Dir/File`. It screens the
   trio, targets all three builds and probes axioms of recognized public theorems. Inspect warnings
   and compare the detected names against the intended declarations. Text matching can miss notation,
   section context, changed definition bodies and unusual syntax. Only the comparator checks the
   registered contract. Inspect proof-only helpers before changing visibility. Never copy extra
   lemmas into a reviewed contract just to silence the screen. If files change during verification,
   discard stale results and coordinate with the author. Report local and Linux sandbox results separately.
   A single `CoelestisShared` module: `verify_module.py --shared Dir/File` (or a `CoelestisShared/…` path) screens forbidden tokens, builds it and probes its public theorems' axioms.
   Read the `REVIEW` notices in every static handoff. For a proof-only lemma, check downstream
   references, attributes and independent scientific value before deciding its visibility. For
   a public theorem or a lemma mirrored in Statements, check its active local proposition ID.
   A numbered declaration missing its mirror also needs review. The notices are advisory and
   perform no edits. Preserve existing IDs and use the registration workflow for new ones.
6. **Register only with owner approval** following [registration](reference/registration.md).
   Full registration includes proposition pre-review notes and title ratings unless deferred.
   These do not grant human review. Compare `"$S/checks.sh" <theory-or-proposition-ID> …`
   before and after editing. Imported dependencies alone never determine draft ownership. A scope-closed child does not complete its broader parent. Keep the parent `proved-partial` while parent claims remain open, and retire a child only through a recorded migration and permanent tombstone after the parent itself is fully proved and the child has no independent scope, assumptions, provenance or downstream dependency.

## How far to split a proof · 证明拆到哪一步

Keep one coherent argument together by default. Preserve the original hypotheses, quantifiers
and target before restructuring. Choose the first option that solves the actual problem.

1. **Inside the theorem** — use `have` or `calc` for a local estimate, substitution or algebraic
   step. Length, a generic timeout suggestion or the number of available workers alone never
   justifies a new file. Diagnose the expensive expression before splitting for performance.
2. **Same file** — use a `private lemma` for a substantial subargument when a short statement
   makes the main proof easier to follow or isolates a measured bottleneck. Keep related results
   together. Expose a public result when independently meaningful or needed by another caller.
3. **Separate module** — identify a concrete benefit such as reuse across existing files or a
   demonstrated dependency or compilation problem that local lemmas cannot solve. Keep the
   original writer configuration. Avoid one file per tactic, wrapper or intermediate inequality.

Stop when the main argument reads clearly and the original obstacle is resolved. Inline new
one-use helpers that merely repeat their callers' context without clarifying a step. Preserve
existing public contracts. When builds are deferred, report any performance benefit as untested.

For a single target, show how the parts prove it under the original assumptions. If a step is
missing, state the exact implication still needed. Never assume it to close the proof. For several
independent targets, check each directly without manufacturing a conjunction to count another result.

## Routine import and split review

For every new or changed trio, including repairs and assembly files, check just the touched
modules and their consumers before handoff. Keep this step read-only during reviews.

1. Compare proof, statement and test imports. Check the corresponding root files for a
   repeated import of the target, especially after parallel edits. Do not insert a second
   copy. Statements must remain independent of proofs. Flag even a definition-only provider
   under the proof tree for shared-definition review. Do not relax the static gate.
2. For each suspect edge, identify what it supplies, including indirect definitions, instances
   and notation. Trace downstream uses before removing a re-export. Keep direct dependencies
   on APIs actually used. If only a prerequisite is needed, test its defining module.
3. For a new or touched split, ask whether the helper has an independent scientific statement,
   a distinct hypothesis or dependency boundary, another consumer, or measured build value.
   Prefer a local lemma for a single intermediate step. Preserve useful boundaries even in
   short files. Report potential changes to existing modules separately unless authorized.
4. Report unresolved edges or deferred checks with the handoff. A name search alone never
   establishes removability. Run the full scan only for batch reviews or explicit audits
   with `python3.11 -B "$S/audit_imports.py"`. It does not invoke Lean or write snapshots.

## Decide whether a lemma deserves a declaration

Before numbering or extracting a helper, inspect its actual calls in proofs and tests,
its attributes (including simp and instance use), and its statement and scientific meaning.
Search existing local, vendored and Mathlib results for reuse and deduplicate first.

- Keep a short single-use step in a `have` or `calc`. Use a private lemma for a long
  or locally repeated argument when it improves readability.
- Preserve public results used across modules. An independently meaningful scientific
  statement can merit a public declaration even with no current callers.
- Delete only after establishing equivalent coverage and freedom from dependencies,
  including indirect and attribute-driven uses. Check tests and statement contracts.
  Never automatically change visibility, numbering or declarations based on counts.
  Report proposed changes for authorization and verify authorized edits.

## Number public results and report scientific coverage

Use one active proposition ID per public result at registration. A public support lemma
may need an ID for traceability. Label its role in the existing title or note and count it
as a support result. Use `crosslist` when another parent uses the same declaration.
Choose the parent's lead theorem by fidelity to its original scientific claim, and check
for missing source claims independently of the number of declarations. Before adding a
specialization, show what it adds beyond the existing proof, such as a new regime,
weaker hypotheses or an independently useful formula. Cite an equation as stated only
within its source scope. For a derived form, name the source equations and added assumptions.
See [numbering and scientific coverage](../../docs/numbering.md#numbering-and-scientific-coverage).

## Reviewing imports and merging modules · 先查实际依赖

For import cleanup use the [dependency audit](reference/imports.md). Distinguish an import
that can be removed outright from one that must be replaced or moved to a downstream caller.
Keep module dependencies separate from scientific prerequisites in the catalogue.

For a review, report candidates without editing. Before an authorized merge follow the
[module consolidation checklist](reference/consolidation.md). Trace uses of declarations through
indirect imports. One direct importer can expose a result to many downstream proofs. A short
file or an unused-looking import alone is insufficient reason to merge or delete it.

## Writing for the comparator · 让比较器能对上

The comparator checks targets by type, but every other constant it reaches from them, including
definitions and the theorems they embed, must elaborate identically in both trees.
- **Proof-only defs after the contract.** A `def`, `abbrev` or `instance` that only the
  `Coelestis/` file has goes after its last contract definition, or becomes a `have`, a `let` or
  a `local notation`. Earlier, Lean reuses its `_proof_N` lemmas inside later definitions.
- **Contract helpers are public.** A helper used by a contract definition or a theorem statement
  is public and identical in both trees. `private` names carry the module, so they never match.
- **No sorry proofs inside the contract.** A contract definition must not embed a theorem that is
  `sorry` in Statements (`decay'` fields, `(h : …).toLp`, `HilbertBasis.mk h₁ h₂`,
  `Classical.choose h`). Move the definition, its lemmas and their proofs to `CoelestisShared/`,
  import it from both trees and keep the fully qualified names.
- **Named instances.** In a file with a twin, give every `instance`, `local instance` and
  `scoped instance` an explicit name, the same in both trees. Lean's generated names can carry a
  per-tree suffix (`_coelestis` vs `_coelestisStatements`).

Screen with `python3.11 -B "$S/contract_lint.py" Dir/File` (or `--all`); `verify_module.py`
prints its findings as `REVIEW · comparator contract` notices. The lint is textual and advisory.

## Proving practice
- **Hardest step first.** Isolate the risky implication and prove helpers bottom-up. Only Statements may use `sorry`.
- **When local compilation is enabled**, isolate the first error. Fix errors in order: syntax → type errors → the tactic error *below* an
  "unsolved goals" report (which is attached to the `by` line). Don't stack edits on a failing file.
- **Cheap tactics before thinking hard**: `rfl`, `simp`, `norm_num`, `ring`, `field_simp`, `linarith`,
  `nlinarith`, `positivity`, `gcongr`, `omega`, `exact?`/`apply?` (slow; use once, then paste the result).
  `aesop`/heavy `simp` can time out; prefer `simp only [...]` once a proof works.
- **Search Mathlib locally** with `rg` over `.lake/packages/mathlib/Mathlib` for names and statement
  shapes before writing a lemma; follow Mathlib naming (`foo_le_bar`, `.mono`, `_iff`).
- **API drift in this Mathlib version** (seen repeatedly here): check inequality direction before choosing `le_of_tendsto` or `ge_of_tendsto`, inspect `.div` vs `.fun_div`, `Pi.div_def`, `one_div` normal forms,
  `exact_mod_cast` failing where `Nat.cast_pos.mpr` works, `fourier` needing the `AddCircle.` prefix,
  `λ` as an identifier needing `«λ»`. When a name is missing, `rg` for the new one rather than guessing.
- **Port failures** — check the pinned definition. For `eLpNorm` inspect the non-measurable
  branch (⊤). Derive measurability from existing premises or handle that branch explicitly.
  For kernel timeouts, give Tonelli its integrand explicitly, type intermediate equalities and
  isolate scalar arithmetic before `linarith`. Avoid unlimited heartbeats.
- **Physical assumptions are explicit hypotheses** named by meaning (`hPos`, `hUnit`, `hSub`), never
  hidden in definitions. `autoImplicit` is off.
- **Assembly modules** (one file gathering results spread over drafts so an entry can name one `module`):
  expose only scientifically relevant results with hypotheses intact. Combine them only when
  the combined conclusion is meaningful. Use the assembly as the comparator root and list existing
  results directly in `lean`. Each full name must resolve to one public theorem or lemma in the root
  or its transitive same-tree imports, at matching relative paths in `Coelestis/` and `CoelestisStatements/`.
  Exclude `CoelestisShared/`. Avoid wrappers that only restate an imported result. Before replacing a
  numbered wrapper, check type equality in Lean and record the change with `repoint` as described in
  `docs/numbering.md`.

## When a proof will not close · 先核实命题，再检验边界

- **Recheck the positive argument first.** Follow [scientific scope](reference/scientific-scope.md).
  Locate the source theorem, errata, matching formal proof or independent derivation. Compare each
  premise and the conclusion with the exact target. Cite the passage or declaration actually checked.
  Use API-backed bibliography records for catalogue references. A stalled tactic says nothing
  about truth. If the proof applies, reuse it or supply the missing translation.
- **Identify what remains in doubt.** Distinguish the original claim, a stronger generalization,
  an auxiliary lemma and the implication connecting two modules. For a supported claim, test
  the limits of its assumptions. If support is incomplete, label the claim unresolved and target
  the specific doubtful step. Resolve ambiguous readings with the owner before choosing one.
- **Then look for a counterexample, mathematical or experimental.** Try small finite instances,
  degenerate and boundary parameters (zero, one, equal masses, empty or singleton index sets) and
  an exact rational or numerical check. Also look for measured data that contradict the claim
  (for empirical rules, the exceptions reported in the literature). Experimental data count only
  with a `.bib` record and the table or figure they come from.
- **Check the witness against the exact statement.** Verify every hypothesis and show which
  conclusion fails. Prefer an exact calculation or a Lean witness for a mathematical claim.
  A floating-point discrepancy is a lead to check. A witness that violates an existing hypothesis
  can illustrate its role or refute a stronger variant.
- **Report the exact refuted claim.** In read-only or draft work, use the handoff. When catalogue
  edits are authorized, write confirmed counterexamples into the entry's `note`
  (theory or proposition): the claim it refutes, the counterexample, whether it is mathematical
  or experimental, and its source (Lean declaration, or bib key with table or figure). Where
  feasible put a mathematical counterexample in Lean (a `¬` theorem or a test).
- **Only a witness against the exact statement refutes it.** A failed bridge or stronger variant
  leaves the original theorem intact. Report a genuine refutation
  with the smallest correction; the owner decides between `status = "disputed"` with a note, a
  corrected statement (new review), or retirement.
- **Do not narrow by default.** The owner does not prefer narrowing. A narrower statement is
  only a proposal to the owner, and only when the literature or a recorded counterexample shows
  the full claim fails; each added restriction needs its own recorded counterexample. Otherwise
  the full theorem stays owed: say so in the note and set `fidelity` accordingly.
- **No proof and no counterexample:** state the exact missing implication and keep working on
  the full theorem. Never assume it, and never retire an entry only because it is hard
  (retirement rules are in atlas-lean-maintenance).

## Reporting
Give paths, the headline statements verbatim, which draft theorems were used, the verify output
(forbidden tokens, signature count, axiom count), and every gap between what is proved and the entry
name. Never claim a check passed without running it.

## Maintenance
Run `python3.11 -B "$S/../tests/regression.py"` to test links, static screening, slot routing and
error handling with fake executables. It checks that visibility and numbering notices leave
source and catalogue bytes unchanged. This starts no Lean process and writes no project data.
