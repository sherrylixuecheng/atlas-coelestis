# LeanCondensedMatter, vendored and ported to Lean v4.37.0-rc2

## Atlas selection · 2026-12-15

The current workspace retains 289 Lean files under the original module names.
Atlas omitted 444 files from the earlier port, including upstream umbrella imports,
after checking the local and catalogue dependency graph. The retained files include
support for documented port changes and reference material. No retained proof was
rewritten. The original licence and notices remain in this directory.
The omission count includes 9 files previously kept by ambiguous short filenames
in catalogue notes or by dependencies of those matches. Full source paths and
retained imports were checked before excluding them.
The file counts, umbrella targets and build results below describe the initial port.

- Upstream: https://github.com/naoki-cpp/LeanCondensedMatter, commit `9d7183be68f5fed8e0ceeffa65358ca00e460358`
  (2026-12-11), Lean v4.36.0 / Mathlib v4.36.0 (fc4f59e5). Apache-2.0 (`LICENSE`).
- Copied: `LeanCondensedMatter/`, `LeanCondensedMatter.lean`, `LICENSE` (733 Lean files retained).
  Not copied: `scripts/` (contain IO code), `docs/`, `docs-site/`, project notes and build files.
- Ported to Lean v4.37.0-rc2 / Mathlib 0c200c9b (library option `maxSynthPendingDepth = 3` kept from upstream).
  `lake build LeanCondensedMatter` succeeds: 733 modules, no `sorry`, no `axiom`. Five files omitted from the local copy are outside the
  library root and the Atlas import graph: `QuantumMechanics/SingleParticle/Continuum/Continuity/Schwartz{,Spin}Current1D`,
  `QuantumMechanics/SingleParticle/Continuum/SchwartzTwoLevelSchrodinger1D`, `SecondQuantization/Bosonic/Algebra/ParticleNumberCharge`,
  `Transport/Analysis`. They are not used.

## Changes against upstream (3 files)

| File | Cause | Change |
|---|---|---|
| `LeanCondensedMatter/QuantumMechanics/SingleParticle/Continuum/L2/Probability1D.lean` | `SchwartzMap.coeFn_toLp` now takes `p` implicitly plus `hp : p ≠ 0` | `coeFn_toLp ψ 2 volume` → `coeFn_toLp ψ (p := 2) two_ne_zero volume` |
| `LeanCondensedMatter/QuantumMechanics/SingleParticle/Continuum/Hamiltonian/LaplacianSelfAdjoint1D.lean` | same | same |
| `LeanCondensedMatter/SecondQuantization/Fermionic/CompletedSpace/Generator.lean` | `ContinuousLinearMap.bilinearRestrictScalars` now takes both restricted fields explicitly | `bilinearRestrictScalars ℝ` → `bilinearRestrictScalars ℝ ℝ` |

The build still prints 26 deprecation warnings; they are left as upstream wrote them.

To regenerate the diff: download upstream at the commit above and `diff -ru` its directories against these.
