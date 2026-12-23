[PDEAtlas](https://github.com/lean-dojo/PDEAtlas/tree/5667695a5658fd715b2b0066e961f33fe056b258) at `5667695a5658fd715b2b0066e961f33fe056b258`, Apache-2.0. The selection includes 200 dependency modules for EA-25 and three additional modules for FL-22. The 42 modules excepted in NOTICE are excluded. Compatibility ports by GPT-6.1 Sol medium.

- `PDE/Spaces/Sobolev/Approximation/Mollification/SobolevApproximation/Truncation.lean` — replace two direct uses of MemLp as a seminorm inequality by MemLp.eLpNorm_lt_top; statements unchanged. GPT-6.1 Sol medium.
- `PDE/Spaces/Sobolev/Calculus/Pullback/FirstOrder/LocalizedPullback.lean` — convert finite-exponent bounds via memLp_iff_eLpNorm_of_ne_zero (Fact 1≤p) and the top-exponent bound via memLp_exponent_top; statements unchanged. GPT-6.1 Sol medium.
- `PDE/Spaces/Sobolev/Calculus/Pullback/FirstOrder/PullbackBounds.lean` — upstream uses the old MemLp definition as an eLpNorm bound. Use memLp_iff_eLpNorm_of_isFiniteMeasure on the compact-restricted finite volume, preserving the permitted p=0 case; statement unchanged. GPT-6.1 Sol medium.
- `PDE/Spaces/Sobolev/Calculus/Slicing/FirstOrder.lean` — convert the L1 mollification seminorm bound with memLp_iff_eLpNorm_of_ne_zero and use MemLp.eLpNorm_lt_top; statements unchanged. GPT-6.1 Sol medium.
- `PDE/Spaces/Sobolev/Inequalities/Sobolev/FirstOrder/Global.lean` — use MemLp.eLpNorm_lt_top for derivative norm bounds. Add explicit p'≠0 hypothesis to internal general memLp_pStar_of_sobolevSpace, because Lean 4.37 MemLp at exponent zero requires finite support measure whereas the old norm condition did not. Its unique internal caller uses pStar under p<n and derives pStar≠0 from one_le_pStar, so exported embedding consumers and both selected Betti statements are unchanged. Convert finite norm result with memLp_iff_eLpNorm_of_ne_zero. GPT-6.1 Sol medium.


FL-22 imports `BurgersEquation.ColeHopf.coleHopfTransform_solvesViscousBurgersOn`.
The upstream Cole–Hopf module
`PDE/Hyperbolic/ConservationLaw/Burgers/ColeHopf.lean` requires two further modules:
`PDE/FDeriv/PartialDeriv/Regularity.lean` and `PDE/FDeriv/PartialDeriv/OpenSet.lean`.
All three are from the pin above, preserve the upstream Apache-2.0 licence
headers, and are outside the exceptions in NOTICE. The other imports are
already present in the PDEAtlas and SymLean slices.

## Extension at the newer pin (2026-12-21)

[PDEAtlas](https://github.com/lean-dojo/PDEAtlas/tree/31093401370ba22116568624ad96f6999631386e) at
`31093401370ba22116568624ad96f6999631386e`, Apache-2.0, upstream Lean v4.37.0 and Mathlib `b19a33db`.
The library now mixes two pins. Every file listed below comes from `31093401`; every other file stays at
`5667695a` above. The 152 older files that the new selection imports were not upgraded: 134 are
byte-identical at both pins, and 18 differ upstream (including the five ported files above) but the
selected modules build against the vendored versions. The selection supports the local 2026-12-21 PDEAtlas audit
(CE-10 weak spectral theory, FL-20 sine completeness and interval heat flow). Entry modules:
`PDE.Elliptic.Variational.WeakSpectrum`, `PDE.Elliptic.Variational.DirichletSpectrum`,
`PDE.Analysis.Fourier.SineSeries.IntervalL2`, `PDE.Parabolic.Heat.Spectral.L2Cauchy`,
`PDE.Parabolic.Heat.Spectral.IntervalCauchy`. Their import closure contains none of the 42 modules
excepted in NOTICE and no upstream file with `sorry` or `axiom`. The SymLean modules come from the
existing `vendor/BettiCAS` pin. Porting edits by Claude Opus 5.5 medium; statements unchanged.

- `PDE/Analysis/Integration/DerivativeEnergy.lean` — upstream imports `CAS.IntegrationTactic`, which is
  absent from the vendored SymLean pin `27d1ee4c`. Replace that import by
  `Mathlib.Analysis.SpecialFunctions.Integrals.Basic` and the seven `cas` calls by explicit Mathlib proofs
  (`integral_comp_sub_left`/`_right` with `integral_id`, `ring`, `field_simp`, a `HasDerivAt`
  combinator chain, and `integral_eq_sub_of_hasDerivAt` with a polynomial antiderivative). Claude Opus 5.5 medium.
- `PDE/Parabolic/Heat/Spectral/HilbertEvolution.lean` — `NNReal` is a subtype at our Mathlib, so
  `t.val_nonneg` becomes `NNReal.coe_nonneg t` (four places); `FunLike.coe_sub` becomes `lp.coeFn_sub`
  in the Parseval `simpa`. Claude Opus 5.5 medium.
- `PDE/Spaces/Sobolev/Inequalities/Poincare/BoundedDomain.lean` — `pow_le_pow_left` is not available
  for `ℝ≥0∞` at our Mathlib; use `pow_le_pow_left₀ zero_le`. Claude Opus 5.5 medium.

Unchanged new files at `31093401` (55):
`PDE/Analysis/Calculus/Periodic.lean`, `PDE/Analysis/Fourier/SineSeries/IntervalData.lean`, `PDE/Analysis/Fourier/SineSeries/IntervalL2.lean`, `PDE/Analysis/Fourier/SineSeries/IntervalLp.lean`, `PDE/Analysis/Fourier/SineSeries/IntervalReflection.lean`, `PDE/Analysis/Fourier/SineSeries/IntervalRestriction.lean`, `PDE/Analysis/Fourier/SineSeries/Reconstruction.lean`, `PDE/Analysis/Fourier/SineSeries/SmoothData.lean`, `PDE/Analysis/Fredholm/CompactAdjoint.lean`, `PDE/Analysis/Fredholm/CompactPerturbation/ClosedRange.lean`, `PDE/Analysis/Fredholm/MassPullback.lean`, `PDE/Analysis/Fredholm/Nullity.lean`, `PDE/Analysis/Fredholm/WeakForm/Adjoint.lean`, `PDE/Analysis/Fredholm/WeakForm/Alternative.lean`, `PDE/Analysis/Fredholm/WeakForm/Reduction.lean`, `PDE/Analysis/MeasureTheory/Lp/ConstantMultiplier.lean`, `PDE/Analysis/MeasureTheory/Lp/Continuous.lean`, `PDE/Analysis/MeasureTheory/Lp/SquareIntegral.lean`, `PDE/Analysis/Spectral/CompactOperator.lean`, `PDE/Analysis/Spectral/CompactSelfAdjoint.lean`, `PDE/Analysis/Spectral/Enumeration.lean`, `PDE/Analysis/Variational/LaxMilgram.lean`, `PDE/Analysis/Variational/Rayleigh.lean`, `PDE/Analysis/Variational/Spectral.lean`, `PDE/Analysis/Variational/WeakSolution.lean`, `PDE/Elliptic/Variational/DirichletSpectrum.lean`, `PDE/Elliptic/Variational/DivergenceForm.lean`, `PDE/Elliptic/Variational/FredholmAlternative.lean`, `PDE/Elliptic/Variational/LowerOrderForm.lean`, `PDE/Elliptic/Variational/PrincipalForms.lean`, `PDE/Elliptic/Variational/ShiftedDivergenceForm.lean`, `PDE/Elliptic/Variational/ShiftedDivergenceForm/Existence.lean`, `PDE/Elliptic/Variational/ShiftedDivergenceForm/Solution.lean`, `PDE/Elliptic/Variational/WeakSpectrum.lean`, `PDE/Parabolic/Heat/SeparationOfVariables.lean`, `PDE/Parabolic/Heat/Spectral/Estimates.lean`, `PDE/Parabolic/Heat/Spectral/Initial.lean`, `PDE/Parabolic/Heat/Spectral/Interval.lean`, `PDE/Parabolic/Heat/Spectral/IntervalCauchy.lean`, `PDE/Parabolic/Heat/Spectral/L2Cauchy.lean`, `PDE/Parabolic/Heat/Spectral/L2Evolution.lean`, `PDE/Parabolic/Heat/Spectral/Regularity.lean`, `PDE/Representations/SeparationOfVariables.lean`, `PDE/Spaces/Sobolev/Approximation/Mollification/SobolevApproximation/Cutoff/Bounds.lean`, `PDE/Spaces/Sobolev/Approximation/Mollification/SobolevApproximation/Cutoff/FDeriv.lean`, `PDE/Spaces/Sobolev/Boundary/ZeroTrace/ExtensionByZero.lean`, `PDE/Spaces/Sobolev/Boundary/ZeroTrace/WkpExtensionByZero.lean`, `PDE/Spaces/Sobolev/Compactness/Rellich/CellAverages.lean`, `PDE/Spaces/Sobolev/Compactness/Rellich/EuclideanGrid.lean`, `PDE/Spaces/Sobolev/Compactness/Rellich/SmoothTranslation.lean`, `PDE/Spaces/Sobolev/Compactness/Rellich/Topology.lean`, `PDE/Spaces/Sobolev/Compactness/Rellich/Translation.lean`, `PDE/Spaces/Sobolev/Compactness/Rellich/ZeroExtension.lean`, `PDE/Spaces/Sobolev/Inequalities/Poincare/Closure.lean`, `PDE/Spaces/Sobolev/Inequalities/Sobolev/FirstOrder/Smooth.lean`
