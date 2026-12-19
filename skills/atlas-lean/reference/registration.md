# Registering an entry (catalogue, review notes, proof queue)

Register only with owner approval. Before editing, run the checkout's
`"$S/checks.sh" EA-20` (substitute the affected IDs). Keep the output outside the repo for
comparison. A prior example illustrates structure. The live catalogue and numbering policy govern.

Splitting Lean code alone changes no scientific IDs, status or coverage. A numbered proposition
should answer a scientific question a reader could ask independently. Several such answers can
share a file and a theory ID. Keep implementation helpers and re-exports out of the count.
If only a subclaim is proved, document the remaining gap before considering a separate admission.

## Shared-file discipline
- Shared files: `Coelestis.lean`, `CoelestisStatements.lean`, `CoelestisTest.lean`, `catalog/*.toml`,
  `catalog/refs/*.bib`, `docs/proposition-review/*`, `docs/proof-queue.md`, `titles.json`.
- Other sessions (Claude and Codex) edit them concurrently. Re-read a file immediately before editing,
  make the smallest targeted edit, never rewrite or re-serialise a whole file (`titles.json`: text
  insertion only). Back up each file first.
- Before creating an entry, check again that no other session has already registered the same module
  or theorem (search `catalog/` for the module name). If one has, stop and report.

## Steps
1. **Wire** the module, and any draft it imports that is not yet wired, insert-only into the three root
   import files, each with its Statements/Test sibling. Check the line is not already present.
2. **Catalogue entry**: `status`, `contribution` (`direct`/`derived`), `depends`, `module`, `lean`
   (every name must be declared in the `module` file itself, or `check_catalog.py` fails), `by`,
   `propositions` (explicit ids `XX-NN.k`, names that state the hypotheses truthfully, `depends` between
   propositions), `ref`, `note`. The note states the setting, assumptions, exclusions and actual pending checks.
   - **Split** only when a narrower result deserves an independent theory. Give the child its
     own unused theory ID and proposition IDs. Keep the original ID for the broader parent.
     A local parent with incomplete scope needs an active local proof in `crosslist` for
     `proved-partial`. Keep existing links. Imported parents follow the extensions policy.
   - **Draft ownership** is about unresolved scientific claims. For each old `draft_modules`
     member, map its pending claims to the child's registered declarations. Remove it from the
     parent only if all its pending work has been accounted for or explicitly transferred to
     another tracked entry. Retain mixed or shared drafts with remaining parent claims. An
     imported helper can still contain open work. An unused import proves nothing. Use import
     closure for build wiring only. Omit an empty list. If ownership is unclear, resolve it
     before changing the list.
   - **Promotion** keeps the theory ID and existing proposition identities. First reconcile
     active IDs, tombstones, historical migrations and crosslists. For a first set of owned
     propositions with no prior allocations use `.1`, `.2`, … in deliberate scientific order.
     For additions append above the highest allocated suffix, skipping reserved IDs. Never
     derive IDs from declaration order, copy a crosslisted ID or number a wrapper again.
     EA-20 owns EA-20.1 through EA-20.7 and separately crosslists EA-37.1. With an existing
     `.1` and retired `.2`, the next ordinary addition is `.3`. Follow `docs/numbering.md`
     for any reassignment. Use `proved` only for full stated scope with the required gates.
     It cannot carry `draft_modules`. If parent claims remain, keep partial coverage and
     register the narrower result separately. Account for other unfinished drafts before promotion.
3. **Authorship** — distinguish assignment from completed work. For each module match the file
   and declarations to a writer's completion handoff with confirmed runtime model and effort,
   a creation patch paired with its writing-session record, or explicit owner confirmation of
   who wrote that exact revision. A queue row can point to this evidence. A claim, scheduled
   model, Git committer, reviewer, build or comparator alone cannot identify the author.
   Use `by` only for the confirmed local proof author on the owning entry. Credit underlying
   drafts separately in the handoff with evidence, not as new assembly work. Preserve existing
   credit and `from`. If evidence for a required attribution is missing or conflicting, leave
   it unresolved in the handoff and ask the owner before registration. Never guess a label.
4. **References** — look up the actual theorem and any correction. Use checked API records with
   doi/eprint/isbn in `catalog/refs/<same stem>.bib`. Metadata alone cannot verify a scientific claim.
   Keep unverified references out of `ref`. Never invent proposition dependencies from theory edges.
5. Check the target trio, then run `python3.11 scripts/check_catalog.py`. Reconcile existing IDs and
   crosslinks before any migration. Preserve imported parents and use the extensions policy for local
   improvements. Retain remaining partial drafts when promoting a subset.
6. **Comparator** — with builds authorized, run `"$S/lean_slot.sh" compare XX-01` for the actual ID
   on sandbox-capable Linux. Only for trusted local code with permission to run unsandboxed use
   `compare-local`. Require exit zero and acceptance for this ID. Both modes write comparator configs.
   Calling `scripts/comparator.py` without `--run` only generates configs.
7. **Three separate decisions.**
   - Proof verification alone never edits review records. Human `reviewed` is never set by
     the agent. Flag changed statements for renewed human review.
   - Complete registration includes AI pre-review metadata for each new active proposition.
     Unless explicitly deferred, read the declaration and definitions following
     [scientific scope](scientific-scope.md). Add one record to the direction's
     `docs/proposition-review/directions-01-20.json`, `directions-21-40.json` or
     `directions-41-55.json` with `id, lean, assumptions, conclusion, gap, role, evidence`.
     Use the exact declaration path and line (`path.lean#L123`). In `titles.json` add
     `id, title` for a genuinely accurate title. For `broad`, `narrow` or `wrong`, also give
     `name, suggested_name, reason`. Follow `docs/proposition-review/README.md`.
     Recheck changed declarations and titles individually. Never bulk-assign ratings.
   - If pre-review is deferred, no placeholder satisfies the gate. Hand off the IDs, paths,
     lines, missing records and next reviewer task. Keep registration pending until completed.
8. Run `"$S/checks.sh" EA-20 EA-37.1` with the actual parent and affected IDs. A theory ID
   selects its children, a proposition ID only itself. Compare both runs by ID and issue.
   `[target]` and `[other]` describe scope, not authorship or age. Without a baseline, origin
   is unknown. Report missing notes, missing ratings, stale evidence and unrelated failures
   separately. Do not edit other sessions' records. Any failing check still blocks a clean run.
9. Re-read the live queue. Update only the authorized rows. Preserve pending verification and claims
   until the applicable checks pass. Report outstanding human and sandbox checks explicitly.
