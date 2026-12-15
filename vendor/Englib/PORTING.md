# Englib, vendored and ported to Lean v4.37.0-rc2

## Atlas selection · 2026-12-15

The current workspace retains 9 Lean files under the original module names.
Atlas omitted 627 files from the earlier port, including upstream umbrella imports,
after checking the local and catalogue dependency graph. The retained files include
support for documented port changes and reference material. No retained proof was
rewritten. The original licence and notices remain in this directory.
The omission count includes 1 files previously kept by ambiguous short filenames
in catalogue notes or by dependencies of those matches. Full source paths and
retained imports were checked before excluding them.
The file counts, umbrella targets and build results below describe the initial port.

- Upstream: https://github.com/englib-community/Englib, commit `17a1a27b1352ec2898a5c92a99ef948289605add`
  (2026-12-11), Lean v4.36.0 / Mathlib v4.36.0 (fc4f59e5), Physlib v4.36.0. Apache-2.0 (`LICENSE`, `NOTICE`).
- Copied: `Englib/`, `Englib.lean`, `LICENSE`, `NOTICE` (636 .lean files).
  Not copied: `Tests/`, `FastCheck.lean`, `CheckCert.lean`, `scripts/`, `examples/`, `python/`, `matlab/`,
  `mathematica/`, `schemas/`, `docs/`, `action.yml` and build files (the `lean_exe` and test targets are dropped).
- Physlib: only `Englib/Core/Units.lean` imports Physlib (`Physlib.Units.ISQDimensionBase`). It is served by the vendored
  Physlib in `vendor/physlib/` (commit `7d983883c51c3b2519026b9fff4a1d9d6bc44ad2`, the commit Englib's manifest pins).
  Until lean_dft was imported, a three-file subset (`vendor/physlib-units`, approved by the user 2026-12-12) did this;
  those files are identical to the full copy.
- `Englib/Cert/Check.lean` defines runtime file-reading functions (certificate checker); nothing runs at build time.
- Ported to Lean v4.37.0-rc2 / Mathlib 0c200c9b (`autoImplicit = false` as upstream). All 636 files build with no
  `sorry` and no `axiom`.

## Changes against upstream (1 file)

| File | Cause | Change |
|---|---|---|
| `Englib/Core/Div3.lean` | `hasFDerivAt_prodMk_left/right` no longer reached through the existing imports | added `import Mathlib.Analysis.Calculus.FDeriv.Prod` |

The build still prints 3 deprecation warnings; they are left as upstream wrote them.

To regenerate the diff: download upstream at the commit above and `diff -ru` its directories against these.
