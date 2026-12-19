# Finite-velocity BGK selection

Original project by Xavier Callens / MechanicaFluidorum Program / SocrateAI Lab.
[Release v5.8.0](https://github.com/xaviercallens/OpenAI-NSE-Epistemic-Audit/releases/tag/v5.8.0) resolves to commit `0000a7d2d1332e1c1753c893cee28f67b41126d3`.

- Source [`03_Lean4_Topological_Censorship/src/NonlinearBGKEntropy.lean`](https://github.com/xaviercallens/OpenAI-NSE-Epistemic-Audit/blob/0000a7d2d1332e1c1753c893cee28f67b41126d3/03_Lean4_Topological_Censorship/src/NonlinearBGKEntropy.lean) is copied byte for byte to [`NonlinearBGKEntropy.lean`](NonlinearBGKEntropy.lean).
- The upstream copyright and [CC BY 4.0 notice](LICENSE) and [disclaimer](LEGAL_NOTICE_AND_CITIZEN_SCIENCE_DISCLAIMER.md) are retained. The selected file is redistributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
- The upstream project uses Lean v4.34.0-rc2. The selected source builds unchanged with Atlas v4.37.0-rc2 and imports only Mathlib.
- The selected declarations are `NonlinearBGKEntropy.entropic_eq_minimizes` and `NonlinearBGKEntropy.bgk_step_entropy_decreases`. Both use `propext`, `Classical.choice` and `Quot.sound`. Other declarations share the upstream file.

Catalogue scope: see NE-29.
