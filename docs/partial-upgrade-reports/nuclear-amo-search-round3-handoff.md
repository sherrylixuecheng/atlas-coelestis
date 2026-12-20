# Nuclear / AMO / Spectroscopy partial-upgrade search round 3

Search date: 2026-12-20.

The scoped catalogues contain three `proved-partial` entries, all in
`catalog/40_AMOPhysics.toml`: AM-24 (Sisyphus cooling), AM-28
(Gross–Pitaevskii ground state), and AM-29 (Fano line shape). The NuclearPhysics
catalogue (`catalog/39_NuclearPhysics.toml`) and VibrationRotation/Spectroscopy
catalogue (`catalog/19_VibrationRotation.toml`) contain no `proved-partial`
entries.

No clean candidate was available for this round. The proof files for all three
AMO entries are concurrently modified in the working tree:

| entry | proof file | statement/test state |
|---|---|---|
| AM-24 | `Coelestis/AMOPhysics/SisyphusIsotropicRecoil.lean` | statement and test are unchanged at 2026-12-17 14:30 |
| AM-28 | `Coelestis/AMOPhysics/GrossPitaevskiiDensityMix.lean` | statement and test are unchanged at 2026-12-17 14:29 |
| AM-29 | `Coelestis/AMOPhysics/FanoChannelElimination.lean` | statement and test are unchanged at 2026-12-17 14:11 |

`git status --short` reports each proof file as modified, so advancing any of
these entries would overlap concurrent proof work. The catalogue files are
also modified in the shared working tree. No files were changed by this
search, and no Lean build, comparator, or snapshot command was run.
