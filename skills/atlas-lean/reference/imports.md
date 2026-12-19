# Lean import audit · 导入复验

For each candidate record the imported module, the importing file, the actual consumers,
the proposed replacement and the verification result. Keep the original working copies
outside the checkout. Respect active claims and any build deferral.

From the checkout root run `python3.11 -B skills/atlas-lean/scripts/audit_imports.py`.
It prints JSON without running Lean. Counts include the four entry points when present.
Check `duplicate` and `missing` first. In `statement_boundary` the last flag means the
provider has a detectable theorem or lemma. Inspect shared definitions separately.
`alternate_path` shows reachability, not redundancy. Keep direct imports of APIs in use.
`no_name_hit` lists proof edges and possible downstream users. `indirect_use` identifies
local prerequisites whose names occur in the caller and whose import paths would all
disappear on deletion. Check Mathlib and implicit dependencies even for an empty list.
`split_review` ranks same-draft pairs by combined lines, excluding
other direct clients except the provider's own test and entry points. Apply the scientific
boundaries in [consolidation](consolidation.md) before recommending any merge. This lexical
screen can miss syntax extensions, generated names and re-exports. Never auto-edit from it.

## Locate the dependency

1. Inspect proof, statement and test imports. Follow reverse imports transitively. Search
   for qualified and unqualified declarations, notation, instances, attributes and tactics.
   A missing name in the immediate caller is a lead, never proof of redundancy.
2. Identify which module supplies each required declaration. A file can need a definition
   without using the stronger theorem that happens to import it. Prefer the defining module.
   If a removed parent supplied Mathlib, check which Mathlib modules are actually needed.
   A successful blanket Mathlib import does not establish minimality or faster builds.
3. Check consumers farther down the chain. For example, a leakage estimate can use only a
   matrix definition while a later strict bound uses determinant positivity. Import the
   definition at the estimate and the determinant theorem at the strict bound. Check for
   cycles and preserve intentional public re-exports.

## Test the change

- If compilation is authorized, compare the unchanged file and a temporary copy with only
  the candidate import removed, using the same checkout, toolchain and shared slot runner.
  If deletion fails, try the direct provider. A failure on the unchanged control is a
  separate finding. Recheck missing or stale dependency artifacts before blaming source.
- Classify each edge as **remove**, **replace**, **move to consumers**, **retain** or
  **unresolved**. Give the first diagnostic or the declaration justifying the decision.
  A read-only review stops here. Report static-only findings as provisional.
- For authorized edits, recheck the working copies before writing. Mirror local dependencies
  on the statement side without importing proofs there. Preserve theorem types, tests,
  authorship, IDs and scientific coverage. Do not infer catalogue edges from Lean imports.
- Run static screens, then targeted builds of each changed trio and its affected consumers
  in the checkout through the shared slots. A test importing an old compiled module cannot
  validate a modified temporary proof. Check axioms and applicable comparator gates separately.
  Recheck for concurrent changes before reporting success. List deferred checks explicitly.
