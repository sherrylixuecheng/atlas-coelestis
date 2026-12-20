# Chemistry partial-upgrade search round 2

Date: 2026-12-20

The requested directions were scanned for catalogue entries with
`status = "proved-partial"`. Only two candidates are present.

| Entry | Catalogue | Relevant files | Clean candidate? |
|---|---|---|---|
| TH-35 | `catalog/18_Thermodynamics.toml` | `Coelestis/Thermodynamics/CoolingWorkLadder.lean` and the other `Cooling*` modules | No. The catalogue is modified in the working tree, and `CoolingWorkLadder.lean` is modified. |
| SF-09 | `catalog/23_Surface.toml` | `Coelestis/Surface/WulffParallelBody.lean` and the `Wulff*` modules | No. The catalogue is modified in the working tree, and `WulffParallelBody.lean` is modified. |

Observed mtimes were `catalog/18_Thermodynamics.toml` 2026-12-20 00:33:50,
`Coelestis/Thermodynamics/CoolingWorkLadder.lean` 2026-12-20 02:30:58,
`catalog/23_Surface.toml` 2026-12-19 23:38:01, and
`Coelestis/Surface/WulffParallelBody.lean` 2026-12-20 02:30:58.
`git diff --stat` reports edits in all four files. The surrounding statement and
test trees also contain concurrent additions and modifications. No honest
assembly was made because neither proved-partial parent is a clean, unowned
candidate under the round's constraints.
