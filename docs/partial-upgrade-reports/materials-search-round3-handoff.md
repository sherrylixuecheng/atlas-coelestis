# Materials search round 3 handoff

Date: 2026-12-20

I scanned proved-partial entries in the requested catalogue files `catalog/50_DefectsDiffusion.toml`, `catalog/55_Microstructure.toml`, `catalog/42_Nonequilibrium.toml`, `catalog/41_CriticalPhenomena.toml`, `catalog/51_PhaseTransformations.toml`, and `catalog/54_MaterialsResponse.toml`. I did not promote an entry or edit any catalogue, proof queue, snapshot, or root import.

No clean candidate was available. The catalogue files for DefectsDiffusion, Microstructure, CriticalPhenomena, and PhaseTransformations are already modified in the shared worktree. The Nonequilibrium and MaterialsResponse catalogues are also modified, and their relevant assembly files are untracked concurrent work. In particular, `git status --short` reports modifications to `catalog/42_Nonequilibrium.toml` and `catalog/54_MaterialsResponse.toml`, plus untracked files under `Coelestis{,Statements,Test}/Nonequilibrium` and `.../MaterialsResponse`. Therefore changing any proved-partial entry would overlap concurrent work.

The proved-partial entries found were NE-16, MR-15, MK-12, MK-14, MK-15, CP-03, CP-05, CP-06, CP-11, CP-18, CP-19, and CP-22. Their draft statement/proof/test triples are present with mixed timestamps, but the shared catalogue and assembly files prevent a safe one-entry upgrade. MR-15 was the closest-looking finite/full-spectrum assembly, yet its catalogue is modified and its `ShockleyQueisserGlobalMaximum` proof was updated on Dec 20, so it is not an isolated candidate.

Recommended next step is to rerun the same status and mtime scan after the concurrent catalogue edits settle, then select one entry whose catalogue and all three Lean files are clean relative to `HEAD`.
