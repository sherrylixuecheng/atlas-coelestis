# Catalog directions 20–33 partial-upgrade search · round 5

**Date:** 2026-12-20
**Scope:** `catalog/20_*` through `catalog/33_*`, excluding the known concurrent directions 21, 23, 26, 27, 28, 32, and 33.

## Search result

After excluding the concurrent directions, only two `proved-partial` entries remain in scope:

- **SP-13** in `catalog/24_Spectroscopy.toml`, Wiener–Khinchin/Kubo line shape.
- **CE-10** in `catalog/31_ChemicalEngineering.toml`, Graetz problem and Lévêque solution.

No other directions 20–33 produced an in-scope `proved-partial` candidate.

## Concurrency gate

Neither entry is a clean candidate in the shared worktree.

- **SP-13** has a clean catalogue file at the time of this scan, but its supporting directory has active concurrent work. Tracked proof modules `Coelestis/Spectroscopy/RectangularLagReduction.lean` and `Coelestis/Spectroscopy/StationaryPeriodogram.lean` are modified, and the statement/test side contains a large set of untracked Kubo and dipole files, including `KuboWienerKhintchineLimit.lean`, `DipoleHermitianWindowLimit.lean`, and `DipoleSpectrumNonnegative.lean`. This is the same theorem family and cannot be safely assembled independently.
- **CE-10** has an active catalogue modification in `catalog/31_ChemicalEngineering.toml`. Its proof and statement/test directories also contain concurrent Graetz additions, including `GraetzFirstModeSigned.lean`, `GraetzGreenEnergy.lean`, `GraetzParentFiniteModeConvergence.lean`, and `GraetzUniformGapTail.lean`.

The shared worktree therefore offers no uncontested candidate for an honest parent-range assembly in this round. No Lean build, comparator, catalogue check, proof-queue edit, sandbox receipt, snapshot, or root-import change was made.

## Closure path when stable

SP-13 remains the shorter conceptual route once its Kubo/dipole branch is stable. The smallest honest assembly should expose only the already formalized finite-window spectrum and Kubo phase-envelope consequences under their explicit integrability and stationarity hypotheses, while retaining the missing identification with a stationary driven-dipole covariance as partial. CE-10 should remain scoped to its separately proved radial mode, Green solution, and finite/asymptotic bounds until the full circular-tube eigenfunction and Nusselt-limit argument is available.
