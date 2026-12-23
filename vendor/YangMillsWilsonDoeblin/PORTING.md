# Wilson finite-volume transfer contraction

[umpolungfish/yang-mills-lean4 v2.0.0](https://github.com/umpolungfish/yang-mills-lean4/tree/6275cf107726736268d2aae09993cdc2188b320f), commit `6275cf107726736268d2aae09993cdc2188b320f`. The upstream toolchain is Lean `v4.28.0`. The pinned release identifies the selected code as Apache-2.0 and its original LICENSE and copyright attribution are retained. The [manifest](source-manifest.json) records the original paths and [the patch](source.patch) gives the two complete edits. The original authors retain proof credit. The adapting model was not recorded; credited to Claude Opus 5.5 medium at the owner's direction (2026-12-23).

- `Imscribing/YangMills/WilsonLattice4D.lean` replaces the continuum `ClayReductionBridge` import with direct Mathlib imports for ZMod and the group tactic. It removes `WilsonWeakCouplingContinuumExists` and `clay_yang_mills_of_wilson_continuum` and their accompanying documentation. All finite lattice declarations remain intact.
- `Imscribing/YangMills/LatticeTransferOperator4D.lean` replaces the `PositiveDefiniteKernels` import and namespace opening with direct `WilsonActionBounds4D` and Mathlib exponential and integration imports. It removes `wilsonTransferKernel_pos_semidef` and its accompanying documentation. The kernel definition, symmetry, and uniform bounds remain intact.
- `DoeblinTransferGap4D.lean`, `WilsonActionBounds4D.lean`, and `WilsonDoeblinGap4D.lean` are byte-identical to the pinned release. The latter contains the sole indexed declaration, `Imscribing.YangMills.WilsonDoeblinGap4D.wilsonTransfer_finite_volume_doeblin_gap`.

The Lake target restores the upstream default `autoImplicit = true` for this library because `bondTraceSum_inv` uses implicitly bound dimensions.

The two trimmed module headers retain upstream prose about removed declarations. The indexed theorem uses an explicit Markov row-normalization hypothesis. Its source docstring describes a ground-state interpretation.

The five-module selection passed targeted elaboration and the named axiom audit on Lean/Mathlib v4.37.0-rc2. The selected theorem depends on `propext`, `Classical.choice`, and `Quot.sound`. Recheck with `lake build YangMillsWilsonDoeblin` and `#print axioms Imscribing.YangMills.WilsonDoeblinGap4D.wilsonTransfer_finite_volume_doeblin_gap` after importing `Imscribing.YangMills.WilsonDoeblinGap4D`. Human scientific review is pending.
