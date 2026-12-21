### QA-24 · CSDDamping

[csd-lean4](https://github.com/zblore/csd-lean4/tree/b958212a9c0a24d51d1e02753477ed8f9d6437e5), Apache-2.0, upstream v4.33.0. Unchanged files, no porting edits.

Selected unchanged from v1.5.0-c2-support. For an explicit 2×2 complex matrix map, population decays with exp(−γt) and off-diagonal coherence with exp(−γt/2). The selected results prove trace preservation, composition, and the positive-rate limits of the excited and one off-diagonal entry. Complete positivity and the GKSL generator theorem lie outside this selection. Human scientific review pending.

### Phase estimation (CsdLean4.Mathlib.QuantumInfo)

Added at the same pin, b958212a9c0a24d51d1e02753477ed8f9d6437e5 (tag v1.5.0-c2-support): [`Register.lean`](CsdLean4/Mathlib/QuantumInfo/Register.lean), [`Fourier.lean`](CsdLean4/Mathlib/QuantumInfo/Fourier.lean) and [`PhaseEstimation.lean`](CsdLean4/Mathlib/QuantumInfo/PhaseEstimation.lean), from upstream `CsdLean4/Mathlib/QuantumInfo/`. The three files are byte-identical to the pinned upstream files and import only Mathlib and each other. No porting edits. All three are listed as roots of the `CSDDamping` Lake library so that Lake resolves the internal imports. On Atlas Lean v4.37.0-rc2 they build with deprecation warnings only (`if_pos`, `if_neg`, `Complex.exp_nat_mul`), which are left as upstream wrote them. The kernel audit of `QuantumInfo.applyQFTinv_phaseColumn`, `QuantumInfo.phase_estimation_exact` and `QuantumInfo.phase_estimation_lower_bound` reported only `propext`, `Classical.choice` and `Quot.sound`. Human scientific review pending.
