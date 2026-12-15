# stoodfast-lean, vendored for Lean v4.37.0-rc2

## Atlas selection · 2026-12-15

The current workspace retains 69 Lean files under the original module names.
Atlas omitted 93 files from the earlier port, including upstream umbrella imports,
after checking the local and catalogue dependency graph. The retained files include
support for documented port changes and reference material. No retained proof was
rewritten. The original licence and notices remain in this directory.
The file counts, umbrella targets and build results below describe the initial port.

- Upstream: https://github.com/mark-hallam/stoodfast-lean, commit `7b1c15a06b9442f39abb4b79c4e30c23312b3252`
  (2026-12-10), Lean v4.36.0 / Mathlib v4.36.0 (fc4f59e5). Apache-2.0 (`LICENSE`).
- Copied: `Stoodfast/`, `Stoodfast.lean`, `LICENSE` (162 .lean files).
  Not copied: `docs/`, `docbuild/`, `scripts/`, planning notes (`DECISIONS.md`, `FEASIBILITY.md`, `ROADMAP.md`) and build files.
- Ported to Lean v4.37.0-rc2 / Mathlib 0c200c9b (`autoImplicit = false` as upstream). All 162 files build with no
  `sorry` and no `axiom` (`Feasibility/Medicine.lean` only runs `#print axioms`).

## Changes against upstream (0 files)

0 files changed: the library builds unmodified on rc2.

The build still prints 15 deprecation warnings; they are left as upstream wrote them.

To regenerate the diff: download upstream at the commit above and `diff -ru` its directories against these.
