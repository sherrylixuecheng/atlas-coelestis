### QM-21 · DoubleSlitPhase

[double-slit-phase-geometry](https://github.com/airoman/double-slit-phase-geometry/tree/a4bf3180f3028ed719007e0efcc1904d67d857fe), Apache-2.0, upstream v4.36.0. One import-path compatibility edit.

Path populations are nonnegative and sum to one. With V = 2 gamma sqrt(p1 p2), P = |p1-p2| and gamma in [0,1], V^2 + P^2 <= 1, with equality at gamma = 1. In the prescribed intensity formula gamma = 0 suppresses its cross term. The scalar P is population predictability. Detector distinguishability, a microscopic dephasing model and derivation of the Born rule are outside scope. The coherent intensity extrema already appear in EL-03.4–EL-03.5. The UMST density-matrix candidate has related scope and awaits reconciliation. Human scientific review pending.

Release v1.1.0. Atlas maps the upstream `lean_project/` source prefix to this vendor directory.

- `DoubleSlitPhase/WaveParticleComplementarityEnglert.lean` replaces the removed `Mathlib.Data.Real.Sqrt` import with `Mathlib.Analysis.Real.Sqrt` for Lean v4.37.0-rc2. Fixer GPT-6.1 Sol medium. The selected declarations and proof bodies are unchanged and use only the standard three axioms.
