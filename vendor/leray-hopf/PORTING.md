# LerayHopf torus weak solutions

- Upstream [uda-lab/leray-hopf v0.2.1](https://github.com/uda-lab/leray-hopf/releases/tag/v0.2.1)
- Pinned commit `e704400f2fb2f26b2ee7f4372c3e1ecbbc82f3dc`
- Apache-2.0. See [LICENSE](LICENSE) and [CITATION.cff](CITATION.cff).
- Upstream Lean `v4.31.0-rc2`. Atlas Lean `v4.37.0-rc2`.

FL-14.1 selects `LerayHopf.exists_global_lerayHopf_torus3` in `LerayHopf/Torus/GlobalCapstone.lean`.
The periodic 3-torus solution uses arbitrary divergence-free L² initial data
and positive viscosity. One velocity curve satisfies the homogeneous
separated-variable weak formulation, energy inequality, initial trace,
time-integrable dissipation and other energy-class regularity on every
positive finite horizon. The whole-space capstone is outside this admission.

All paths below are preserved from upstream. Only the selected module and its
transitive source imports are included. Other declarations are retained as
part of those modules.

## Porting edits

- `LerayHopf/Analysis/PlancherelKernels.lean` — Adapt to current Schwartz-space and Lp APIs. Make almost-everywhere strong measurability explicit in the L² seminorm formula, since Mathlib now assigns infinity to nonmeasurable inputs.
- `LerayHopf/Analysis/TensorEdgeGluing.lean` — Permit unfolding of semireducible domain definitions in the two affected local agreement and domain proofs.
- `LerayHopf/Torus/AubinLionsAssembly.lean` — Supply the pre-existing strong measurability witness to the L² seminorm formula.
- `LerayHopf/Torus/ConvectionExtension.lean` — Factor the internal summability argument over an additive commutative group and name the reindexed summable function explicitly. Increase local instance synthesis depth for the space of continuous bilinear maps.
- `LerayHopf/Torus/LimitPassage.lean` — Adapt to the Lp membership API and make the continuity and absolute-value proof goals explicit for newer elaborator transparency.
- `LerayHopf/Torus/RellichEmbedding.lean` — Specify the Fourier-box complement in the updated subtype summation lemma and raise the local heartbeat budget for that proof.
- `LerayHopf/Torus/TraceEnergy.lean` — Make the finite-sum continuity argument explicit, adjust its proof-local heartbeat limit, and adapt convergence in measure to the current Lp convergence lemma.
- `LerayHopf/Torus/ViscousLimit.lean` — Use the current convergence-in-measure lemma, which obtains strong measurability from Lp convergence.
- `LerayHopf/Analysis/BilinearExtension.lean` — Prove `outerCLM_apply` by `rfl`; `rw [LinearMap.mkContinuous_apply]` no longer matches because the stored bound is typed against `innerCLM` (FL-14 whole-space closure, 2026-12-18).
- `LerayHopf/Analysis/BoundedMultiplier.lean` — Swap receiver and argument of `MemLp.smul`, which now takes the scalar function's membership first (2026-12-18).
- `LerayHopf/Analysis/RealComplexLpBridge.lean` — Supply the now-explicit strong measurability argument of `eLpNorm_mono_ae`; use the current argument order of `MemLp.smul` and `eLpNorm_smul_le_mul_eLpNorm` (2026-12-18).
- `LerayHopf/Analysis/SpectralWeakGradient.lean` — Supply the new `p ≠ 0` argument of `SchwartzMap.memLp`; use the current argument order of `MemLp.mul` (2026-12-18).
- `LerayHopf/Bochner/StepFunctionCompactness.lean` — Supply the now-explicit strong measurability argument of `eLpNorm_le_of_ae_bound` from the existing `stepCurve_memLp` lemmas (2026-12-18).
- `LerayHopf/Bochner/TimeSobolev.lean` — Drop the measurability arguments that `tendstoInMeasure_of_tendsto_eLpNorm` no longer takes; the statement keeps its now-unused hypothesis (2026-12-18).
- `LerayHopf/R3/FourierL2.lean` — Supply the explicit measurability arguments of `eLpNorm_congr_norm_ae`; call `SchwartzMap.coeFn_toLp` with implicit `p` and explicit `p ≠ 0` at five sites (2026-12-18).
- `LerayHopf/R3/SpatialCompactness.lean` — Adapt to `MemLp` no longer being a pair (`eLpNorm_ne_top`, `eLpNorm_lt_top`, `aestronglyMeasurable`, `memLp_iff_eLpNorm_of_ne_zero`) and supply the explicit measurability arguments of the `lintegral_rpow_enorm` lemmas (2026-12-18).
- `LerayHopf/R3/TrilinearEstimate.lean` — Supply the new `p ≠ 0` arguments of `SchwartzMap.coeFn_toLp` and `SchwartzMap.memLp` (2026-12-18).
- `LerayHopf/R3/ConvectionOperator.lean` — Call `SchwartzMap.injective_toLp` and `SchwartzMap.coeFn_toLp` with implicit `p` and the new explicit `p ≠ 0` (2026-12-18).
- `LerayHopf/Analysis/FourierParseval.lean` — Call `SchwartzMap.coeFn_toLp` with implicit `p` and the new explicit `p ≠ 0` at three sites (2026-12-18).
- `LerayHopf/R3/RellichBall.lean` — In `componentC_translate_ae`, elaborate the translated almost-everywhere equality before matching it to the goal (`by have hc := …; exact hc`), which avoids an `isDefEq` heartbeat timeout; no heartbeat limit raised (2026-12-18).
- `LerayHopf/R3/StokesFourier.lean` — Call `SchwartzMap.coeFn_toLp` with implicit `p` and the new explicit `p ≠ 0` at two sites (2026-12-18).
- `LerayHopf/R3/FrechetKolmogorov.lean` — Adapt to `MemLp` no longer being a pair (`eLpNorm_ne_top`); pass `NullMeasurableSet` to `MemLp.indicator` (set first) and `eLpNorm_indicator_eq_eLpNorm_restrict`; use the current argument order of `MemLp.smul`; supply the now-explicit strong measurability argument of `eLpNorm_norm` at eight sites (2026-12-18).
- `LerayHopf/R3/SobolevEmbedding.lean` — Call `SchwartzMap.coeFn_toLp`/`SchwartzMap.memLp` with the new `p ≠ 0` argument; supply the now-explicit measurability arguments of `eLpNorm_mono_ae_real`, `eLpNorm_norm`, `eLpNorm_eq_lintegral_rpow_enorm_toReal`, `Lp.eLpNorm_lim_le_liminf_eLpNorm` and `Lp.eLpNorm_le_of_ae_tendsto`; drop those no longer taken by `eLpNorm_add_le` and `tendstoInMeasure_of_tendsto_eLpNorm`; pass `one_ne_zero` to `ContDiff.continuous_fderiv`; adapt to `MemLp` no longer being a pair (2026-12-18).
- `LerayHopf/R3/SchwartzDivFreeBasis.lean` — Call `SchwartzMap.coeFn_toLp` with implicit `p` and the new explicit `p ≠ 0` at two sites (2026-12-18).
- `LerayHopf/R3/GalerkinODE.lean` — Call `SchwartzMap.coeFn_toLp` with implicit `p` and the new explicit `p ≠ 0` at two sites (2026-12-18).
- `LerayHopf/R3/CurlDensity.lean` — Call `SchwartzMap.coeFn_toLp` with implicit `p` and the new explicit `p ≠ 0` at four sites (2026-12-18).
- `LerayHopf/Analysis/LpInterpolation.lean` — Build `MemLp` through `memLp_iff_eLpNorm_of_ne_zero` instead of a pair; supply the now-explicit measurability argument of `eLpNorm_norm_rpow` (2026-12-18).
- `LerayHopf/R3/CurlDensityH1.lean` — Call `SchwartzMap.coeFn_toLp` and `SchwartzMap.memLp` with the new explicit `p ≠ 0`; replace a `positivity` side goal in `tendsto_yukawa_integral` with `sq_nonneg ‖ξ‖` (2026-12-18).
- `LerayHopf/R3/GalerkinODEExistence.lean` — Call `SchwartzMap.coeFn_toLp` with implicit `p` and the new explicit `p ≠ 0` at three sites (2026-12-18).
- `LerayHopf/R3/EnergyWeakLsc.lean` — In `liminf_viscousFormSq_lt_top_ae`, restrict the continuity domain with `Set.Icc_subset_Ici_self` instead of an unannotated binder whose projection no longer elaborates (2026-12-18; rewritten 2026-12-23).
- `LerayHopf/Analysis/WeakLeibniz.lean` — Call `SchwartzMap.coeFn_toLp`/`SchwartzMap.memLp` with the new explicit `p ≠ 0` (exponents 2, 3, 6); supply the measurability argument of `eLpNorm_mono_ae`; drop the measurability arguments `eLpNorm_sub_le` no longer takes; use the current receiver order of `MemLp.mul`, which also removes a heartbeat timeout in `reInt_integrable` (2026-12-18).
- `LerayHopf/R3/ConvectionForm.lean` — Reverse the orientation of four `show`/`exact` steps whose rewritten goals now come out symmetric; use the current argument order of `MemLp.smul` and `eLpNorm_smul_le_mul_eLpNorm`; supply the new `p ≠ 0` to `SchwartzMap.memLp`/`coeFn_toLp` and the measurability argument of `eLpNorm_exponent_top`; adapt to `MemLp` no longer being a pair (2026-12-18).
- `LerayHopf/R3/EnergyClassConvection.lean` — Call `SchwartzMap.coeFn_toLp`/`SchwartzMap.memLp` with the new explicit `p ≠ 0` (ten and one sites); use the current receiver order of `MemLp.mul` at seven sites (2026-12-18).
- `LerayHopf/R3/GalerkinTrilinearBound.lean` — Supply the new `p ≠ 0` of `SchwartzMap.coeFn_toLp`/`memLp`; supply the explicit measurability arguments of `eLpNorm_congr_norm_ae` at four sites; use the current argument order of `eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm` (2026-12-18).
- `LerayHopf/R3/ConvectionExtension.lean` — Supply `p ≠ 0` to `SchwartzMap.coeFn_toLp`; add declaration-local `set_option maxSynthPendingDepth 3 in` before five declarations on the space of continuous bilinear maps, as already done in `LerayHopf/Torus/ConvectionExtension.lean` (2026-12-18).
- `LerayHopf/R3/SpacetimePrecompact.lean` — Adapt to `MemLp` no longer being a pair; restrict the curve's continuity with `Set.Icc_subset_Ici_self` in two `ContinuousOn.mono` steps (the unannotated binders no longer elaborate), sharing one curve-measurability fact; supply the now-explicit measurability argument of `eLpNorm_mono_real` by congruence with the ball-restricted curve minus the ball-restricted step curve (2026-12-18; rewritten 2026-12-23).
- `LerayHopf/R3/ArzelaAscoliTime.lean` — Adapt to `MemLp` no longer being a pair; pass `NullMeasurableSet` to the indicator/restrict lemmas; replace a `simp only` that no longer progresses on a `WeakBilin` goal with `change`; drop the measurability arguments `tendstoInMeasure_of_tendsto_eLpNorm` no longer takes (2026-12-18).
- `LerayHopf/R3/SteklovAverages.lean` — In `eLpNorm_raw_sub_clampedAvg_le`, prove the strong measurability now required by `eLpNorm_le_of_ae_bound` (about 40 lines: extend the curve continuously to `ℝ`, take its continuous primitive `P`; on `[0,T]` the clamped average agrees with the two-piece function built from differences of `P`); rename `HasSubset.Subset.eventuallyLE` → `Filter.EventuallySubset.of_subset` (2026-12-18; rewritten 2026-12-23).
- `LerayHopf/R3/AubinLionsLimitPassage.lean` — `UnifIntegrable` is now a `Tendsto` statement: enter through `unifIntegrable_iff'` and pass `NullMeasurableSet` and the indicator measurability where now required (2026-12-18).
- `LerayHopf/R3/LimitPassage.lean` — Restrict a `ContinuousOn` domain with `Set.Ioc_subset_Ioi_self.trans Set.Ioi_subset_Ici_self` instead of an unannotated binder (2026-12-18; rewritten 2026-12-23).

External Mathlib imports use Atlas's pinned Mathlib. The selected module and
its 42 source dependencies elaborated directly with Atlas's
pinned toolchain. The selected declaration uses only `propext`,
`Classical.choice`, and `Quot.sound`.

## Included upstream files

- `LerayHopf/Analysis/PlancherelKernels.lean`
- `LerayHopf/Analysis/TensorEdgeGluing.lean`
- `LerayHopf/Analysis/TensorIntersection.lean`
- `LerayHopf/Bochner/DiagonalExtraction.lean`
- `LerayHopf/Bochner/ScalarEquicontinuity.lean`
- `LerayHopf/Bochner/WeakLimitToolkit.lean`
- `LerayHopf/EnergyEstimate.lean`
- `LerayHopf/EnergySkeleton.lean`
- `LerayHopf/EvolutionTriple.lean`
- `LerayHopf/Galerkin/DissipativeODE.lean`
- `LerayHopf/Galerkin/Domain.lean`
- `LerayHopf/Galerkin/GlobalContract.lean`
- `LerayHopf/Galerkin/QuadraticField.lean`
- `LerayHopf/Galerkin/SolutionBundles.lean`
- `LerayHopf/R3/Domain.lean`
- `LerayHopf/Torus/AubinLionsAssembly.lean`
- `LerayHopf/Torus/Basic.lean`
- `LerayHopf/Torus/ConvectionExtension.lean`
- `LerayHopf/Torus/ConvectionForm.lean`
- `LerayHopf/Torus/DiagonalGalerkin.lean`
- `LerayHopf/Torus/DivergenceFree.lean`
- `LerayHopf/Torus/Domain.lean`
- `LerayHopf/Torus/EnergyConvection.lean`
- `LerayHopf/Torus/FunctionSpaces.lean`
- `LerayHopf/Torus/GalerkinODECapstone.lean`
- `LerayHopf/Torus/GalerkinODESolve.lean`
- `LerayHopf/Torus/GalerkinProjection.lean`
- `LerayHopf/Torus/GalerkinScheme.lean`
- `LerayHopf/Torus/GlobalCapstone.lean`
- `LerayHopf/Torus/H1Sigma.lean`
- `LerayHopf/Torus/KappaChainExit.lean`
- `LerayHopf/Torus/Leray.lean`
- `LerayHopf/Torus/LimitPassage.lean`
- `LerayHopf/Torus/ModeCompactness.lean`
- `LerayHopf/Torus/ModeTail.lean`
- `LerayHopf/Torus/ProjectionAdjoint.lean`
- `LerayHopf/Torus/RellichEmbedding.lean`
- `LerayHopf/Torus/SobolevTorus.lean`
- `LerayHopf/Torus/SolutionInterfaces.lean`
- `LerayHopf/Torus/TestFamily.lean`
- `LerayHopf/Torus/TraceEnergy.lean`
- `LerayHopf/Torus/VelocityGalerkin.lean`
- `LerayHopf/Torus/ViscousLimit.lean`

## Whole-space capstone (FL-14, added 2026-12-17)

Owner-approved addition from the same pinned commit `e704400f2fb2f26b2ee7f4372c3e1ecbbc82f3dc`.
The candidate selection is `LerayHopf.exists_global_lerayHopf_r3` in `LerayHopf/R3/GlobalCapstone.lean`:
for every divergence-free L² initial datum on ℝ³ and positive viscosity, one curve satisfies the
finite-horizon Leray–Hopf contract at every positive horizon. Its transitive closure is 66 project
modules. 13 were already vendored byte-identical to upstream (including `LerayHopf/R3/Domain.lean`).
`LerayHopf/Analysis/PlancherelKernels.lean` and `LerayHopf/Analysis/TensorEdgeGluing.lean` keep the
porting edits listed above. The 51 files below were copied byte-identical to upstream; thirty-two of them carry the 2026-12-18 porting edits listed above. A comment- and
string-stripped scan found no `sorry`, `admit`, `axiom` declaration, `native_decide`,
`implemented_by`, `unsafe` or `@[extern]` in them.

Status: builds under Atlas Lean `v4.37.0-rc2` (upstream `v4.31.0-rc2`) since 2026-12-18, with the
porting edits listed above. `#print axioms` for `LerayHopf.exists_global_lerayHopf_r3` lists only
`propext`, `Classical.choice` and `Quot.sound`.

- `LerayHopf/Analysis/BilinearExtension.lean`
- `LerayHopf/Analysis/BoundedMultiplier.lean`
- `LerayHopf/Analysis/FourierParseval.lean`
- `LerayHopf/Analysis/LpInterpolation.lean`
- `LerayHopf/Analysis/RealComplexLpBridge.lean`
- `LerayHopf/Analysis/SpectralWeakGradient.lean`
- `LerayHopf/Analysis/WeakLeibniz.lean`
- `LerayHopf/Bochner/GelfandTriple.lean`
- `LerayHopf/Bochner/StepFunctionCompactness.lean`
- `LerayHopf/Bochner/TimeSobolev.lean`
- `LerayHopf/R3/ArzelaAscoliTime.lean`
- `LerayHopf/R3/AubinLionsAssembly.lean`
- `LerayHopf/R3/AubinLionsLimitPassage.lean`
- `LerayHopf/R3/ConvectionExtension.lean`
- `LerayHopf/R3/ConvectionForm.lean`
- `LerayHopf/R3/ConvectionOperator.lean`
- `LerayHopf/R3/CurlDensity.lean`
- `LerayHopf/R3/CurlDensityCapstone.lean`
- `LerayHopf/R3/CurlDensityH1.lean`
- `LerayHopf/R3/CurlSchwartzConstruction.lean`
- `LerayHopf/R3/DiagonalGalerkin.lean`
- `LerayHopf/R3/DivergenceFree.lean`
- `LerayHopf/R3/EnergyClassConvection.lean`
- `LerayHopf/R3/EnergyWeakLsc.lean`
- `LerayHopf/R3/FourierL2.lean`
- `LerayHopf/R3/FrechetKolmogorov.lean`
- `LerayHopf/R3/GalerkinBasisH1.lean`
- `LerayHopf/R3/GalerkinCurveBounds.lean`
- `LerayHopf/R3/GalerkinODE.lean`
- `LerayHopf/R3/GalerkinODECapstone.lean`
- `LerayHopf/R3/GalerkinODEExistence.lean`
- `LerayHopf/R3/GalerkinODESolve.lean`
- `LerayHopf/R3/GalerkinScheme.lean`
- `LerayHopf/R3/GalerkinTimeModulus.lean`
- `LerayHopf/R3/GalerkinTrilinearBound.lean`
- `LerayHopf/R3/GlobalCapstone.lean`
- `LerayHopf/R3/GoodRepresentative.lean`
- `LerayHopf/R3/H1SigmaDensity.lean`
- `LerayHopf/R3/KappaChainExit.lean`
- `LerayHopf/R3/LimitPassage.lean`
- `LerayHopf/R3/Regularity.lean`
- `LerayHopf/R3/RellichBall.lean`
- `LerayHopf/R3/SchwartzDivFreeBasis.lean`
- `LerayHopf/R3/SobolevEmbedding.lean`
- `LerayHopf/R3/SolutionInterfaces.lean`
- `LerayHopf/R3/SpacetimePrecompact.lean`
- `LerayHopf/R3/SpatialCompactness.lean`
- `LerayHopf/R3/SteklovAverages.lean`
- `LerayHopf/R3/StokesFourier.lean`
- `LerayHopf/R3/TrilinearEstimate.lean`
- `LerayHopf/R3/WeightedFourierCommute.lean`
