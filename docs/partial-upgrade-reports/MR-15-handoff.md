# MR-15 handoff

## Concurrency check

MR-15-specific files are already being created or modified in the shared worktree. They are untracked rather than clean baseline files, and their mtimes are current on 2026-12-20. The catalogue is also modified. I therefore did not edit the catalogue, statement, proof, test, root imports, proof queue, sandbox receipts, or generated snapshots.

Observed MR-15 files:

- `CoelestisStatements/MaterialsResponse/ShockleyQueisserFixedGap.lean`
- `CoelestisStatements/MaterialsResponse/ShockleyQueisserRestrictedAssembly.lean`
- `Coelestis/MaterialsResponse/ShockleyQueisserBandGapDerivative.lean`
- `Coelestis/MaterialsResponse/ShockleyQueisserFixedGap.lean`
- `Coelestis/MaterialsResponse/ShockleyQueisserRestrictedAssembly.lean`
- `CoelestisTest/MaterialsResponse/ShockleyQueisserFixedGap.lean`
- `CoelestisTest/MaterialsResponse/ShockleyQueisserRestrictedAssembly.lean`
- `catalog/54_MaterialsResponse.toml`

## Intended shortest closure

The current draft already contains the intended finite assembly pieces:

1. fixed positive Planck photon fluxes represented by `sqPhotonTail source g` and `sqPhotonTail cell g`, with positive source, cell, gain, and emission hypotheses
2. a fixed-gap voltage optimizer from `radiative_diode_optimum`
3. finite cutoff removal at a fixed positive band gap through `spectralWindowEfficiency_tendsto`
4. an interior band-gap stationarity equation from the derivative of `sqPower`

The restricted assembly should combine these pieces while explicitly stating its scope. It should cover finite band-gap/cutoff windows and the maximum-voltage condition. It should leave infinite cutoff, global band-gap optimality, and non-radiative recombination outside the theorem.

## Follow-up checks for the active editor

- Resolve the duplicate `sq_gap_maximizer_dichotomy` declaration currently visible in `ShockleyQueisserFixedGap.lean` before any build.
- Keep the statement and proof theorem signatures synchronized.
- Ensure the catalogue note describes the finite-window and fixed-gap Planck-flux assumptions and the three exclusions above.
- Add only the MR-15 files needed for the assembly. Do not touch unrelated concurrent edits.
