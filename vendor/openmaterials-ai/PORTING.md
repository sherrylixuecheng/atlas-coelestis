# openmaterials-ai (lean/bridge, OMAICalphad), vendored and ported to Lean v4.37.0-rc2

- Upstream: https://github.com/openmaterials-ai/openmaterials-ai, commit `2719d7533c38f2c88ba031e9ad2b7dbda4b381cb`
  (2026-12-11), package `lean/bridge`: Lean v4.35.0 / Mathlib v4.35.0 (`56a005855ea17e0b0958f73ec801ae140b0a1679`),
  Physlib `9b583cb6ef6e9cc537c4d4b786b508de1abbcf42` (not needed here). Apache-2.0 (`LICENSE`, `NOTICE`,
  `THIRD_PARTY_NOTICES`).
- Scope: the atlas rule "port only the import closure of modules that supply catalogue entries". Among the
  Mathlib-only bridge modules, only `OMAICalphad` supplies an exact or partial entry: TH-09 (exact,
  `leverFractions_unique_and_bounds`, the two-phase lever rule). It imports Mathlib only, so the closure is this
  one file. The SM-07 entries (`OMAIPhyslibHarmonicEnsemble`, `OMAIPhyslibModeGruneisen`) need Physlib and are out
  of scope.
- Copied: `lean/bridge/OMAICalphad.lean`, `LICENSE`, `NOTICE`, `THIRD_PARTY_NOTICES`. Not copied: the other 85 files
  of `lean/bridge/` (including every Physlib-dependent module), the rest of the repository, and build files.
- Ported to Lean v4.37.0-rc2 / Mathlib 0c200c9b. The file uses the module system (`module`, `public import`).
- Workspace target `OMAIBridge`: `roots = ["OMAICalphad"]`.
- Build result: 1/1 module built, 0 failures, 0 `declaration uses 'sorry'`, no `axiom` declarations, no
  `native_decide`, no `maxHeartbeats` settings. Remaining warnings are deprecations, left as upstream wrote them.

## Changes against upstream (0 files)

| File | Cause | Change |
|---|---|---|
| (none) | | `OMAICalphad.lean` builds unchanged on rc2. |

Regenerate the diff (upstream checkout at the commit above in `src/openmaterials-ai`):

    diff -u src/openmaterials-ai/lean/bridge/OMAICalphad.lean vendor/openmaterials-ai/OMAICalphad.lean
