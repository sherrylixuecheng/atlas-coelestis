# QuantyraNullCone porting record

Daniel Eric Fredriksen’s [v0.1.0 release](https://github.com/Quantyra/quantyra-null-cone-lean/tree/51846e81eecbc24d004ef0ec6c621c8ad90e8e52)
uses Lean and Mathlib v4.30.0. The selected four Lean files are software
under the upstream [Apache-2.0 licence](LICENSE). See the upstream [NOTICE](NOTICE)
for attribution and the separate licence of the manuscript.

Atlas Lean and Mathlib v4.37.0-rc2 require one import change at
`QuantyraNullCone/Grid.lean:1`. Replace the removed
`Mathlib.Data.Real.Archimedean` with
`Mathlib.Algebra.Order.Archimedean.Real.Basic`. Definitions and theorem
statements are unchanged. The fixer model is unconfirmed and recorded as
`unknown` in `catalog/ports/fixes.toml`.

Verify the selected import closure with `lake build QuantyraNullCone`.

Atlas selection, 2026-12-15. Omitted the import-only umbrella `QuantyraNullCone.lean`. The retained modules build directly. No declaration or proof was edited in this selection.
