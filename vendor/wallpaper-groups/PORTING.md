# wallpaper-groups, vendored and ported to Lean v4.37.0-rc2

## Atlas selection · 2026-12-15

The current workspace retains 40 Lean files under the original module names.
Atlas omitted 11 files from the earlier port, including upstream umbrella imports,
after checking the local and catalogue dependency graph. The retained files include
support for documented port changes and reference material. No retained proof was
rewritten. The original licence and notices remain in this directory.
The file counts, umbrella targets and build results below describe the initial port.

- Upstream: https://github.com/txyyss/wallpaper-groups, commit `8c2765f52faf7747fe88093df42649010a439530`
  (2026-11-19), Lean v4.36.0 / Mathlib v4.36.0 (fc4f59e5). Apache-2.0 (`LICENSE`).
- Copied: `WallpaperGroups/`, `WallpaperGroups.lean`, `LICENSE` (51 Lean files retained).
  Not copied: `docs/`, `AGENTS.md`, `README.md`, build files.
- Ported to Lean v4.37.0-rc2 / Mathlib 0c200c9b (library option `maxSynthPendingDepth = 3` kept from upstream).
  `lake build WallpaperGroups` succeeds: 51 modules built with no `sorry` and no `axiom`. The 4 `WallpaperGroups/Prototype/*`
  files are omitted from the local copy because neither the library root nor Atlas imports them.

## Changes against upstream (1 file)

| File | Cause | Change |
|---|---|---|
| `WallpaperGroups/Geometry/StrongToGeometric.lean` | `parallelepiped` moved to `Mathlib.Geometry.Convex.Parallelepiped` and now takes the scalar field explicitly | `parallelepiped L.realBasis` → `parallelepiped ℝ L.realBasis` (2 call sites) |

The build still prints 2 deprecation warnings; they are left as upstream wrote them.

To regenerate the diff: download upstream at the commit above and `diff -ru` its directories against these.
