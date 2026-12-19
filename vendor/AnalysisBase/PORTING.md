# AnalysisBase · PL-16

[Jacob24876/AnalysisBase-Public](https://github.com/Jacob24876/AnalysisBase-Public/tree/a9f03762a62267ddfeddc2e5151c27ec637bf820) at `a9f03762a62267ddfeddc2e5151c27ec637bf820`.
The 75 Lean files below keep their upstream paths relative to this directory.
Local compatibility changes to that revision are listed below. The original [Apache-2.0 licence](LICENSE)
is included. The pinned archive has no separate NOTICE file.

The [LandauDamping manifest](https://github.com/Jacob24876/LandauDamping-Public/blob/6fc79bc704afe76a1782c4b9bbc52215343449f8/lake-manifest.json) fixes this revision.
Only files reachable from [the independent theorem](https://github.com/Jacob24876/LandauDamping-Public/blob/6fc79bc704afe76a1782c4b9bbc52215343449f8/LandauDamping/Book/PublicAssembly/IndependentTheorem.lean#L18) are included.
This is a dependency of the [PL-16 source port](../LandauDamping/PORTING.md).
It contributes no separately indexed scientific theorem.

Upstream uses Lean v4.29.1 with Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`.
Atlas reuses its own Mathlib and Lean v4.37.0-rc2. The Lake library targets
retain the upstream synthesis depth of 3 and allow 2,000,000 heartbeats for elaboration on the newer toolchain. The PL-16 target built on 2026-12-17 and was rechecked on 2026-12-18. Its independent theorem
depends only on `propext`, `Classical.choice` and `Quot.sound`. Atlas indexes
this result as PL-16.1 with partial coverage of PL-16. Human scientific review is pending.

## Compatibility changes

- `AnalysisBase/Analysis/MultilinearBasisBound.lean` — Use `Finset.prod_le_prod₀` for the two-premise product bound on nonnegative real factors.
- `AnalysisBase/Continuation/BootstrapClosure.lean` — Expose the initial value of the restricted function before rewriting.
- `AnalysisBase/FunctionSpaces/OneDimIntegralEstimates.lean` — Supply strict positivity for the generalized integral bound and simplify the zero power after beta reduction.
- `AnalysisBase/Geometry/PeriodicBoxIntegral.lean` — Mark periodicBox noncomputable because its bound uses Real.pi.
- `AnalysisBase/Geometry/PeriodicBoxTranslation.lean` — Use the implicit argument of zero_le and mark the lattice-translated box noncomputable because it depends on twoPiShift.
- `AnalysisBase/HarmonicAnalysis/ApproximateIdentityL2.lean` — Supply a.e. strong measurability for the updated seminorm APIs, use the top seminorm on nonmeasurable slices to retain the Minkowski inequality, and normalize composition and uncurrying explicitly.
- `AnalysisBase/HarmonicAnalysis/ConvolutionLp.lean` — Update indicator and MemLp APIs and supply measurability for eLpNorm formulas.
- `AnalysisBase/HarmonicAnalysis/Cylinder/Internal/CountLp.lean` — Handle the measurability branch of eLpNorm and use the current MemLp characterization for counting measure.
- `AnalysisBase/HarmonicAnalysis/Cylinder/Internal/TorusBox.lean` — Use AddCircle Fourier lemmas directly and mark the box with pi endpoints noncomputable.
- `AnalysisBase/HarmonicAnalysis/Cylinder/Plancherel/CoeffIntegral.lean` — Prove MemLp through finite eLpNorm at exponent two and supply torus-slice, full-field, and Fourier-coefficient measurability to the squared norm formula.
- `AnalysisBase/HarmonicAnalysis/Cylinder/Plancherel/Identities.lean` — Prove MemLp through finite eLpNorm at exponent two, supplying the coefficient measurability to the squared norm formula.
- `AnalysisBase/HarmonicAnalysis/Cylinder/Plancherel/Slice.lean` — Supply a.e. strong measurability for the updated L2 seminorm identities, modernize MemLp and termwise sum bounds, and use typed equalities across the definitionally equal torus and product measures.
- `AnalysisBase/HarmonicAnalysis/Cylinder/Plancherel/TensorAssembly.lean` — Apply the typed inverse-isometry identity directly so elaboration can unfold the named cylinder L2 carrier to the product L2 space.
- `AnalysisBase/HarmonicAnalysis/Cylinder/Plancherel/TorusFactor.lean` — Unfold the torus Fourier isometry to match definitionally equal additive instances.
- `AnalysisBase/HarmonicAnalysis/Cylinder/SourceNormalized/Coefficient.lean` — Supply Lp measurability in the squared seminorm identities. Use the current quasi-measure-preserving type, a.e. measurable constructors, and transport of a.e. equality through composition.
- `AnalysisBase/HarmonicAnalysis/Cylinder/SourceNormalized/EtaDeriv.lean` — Use the renamed Mathlib integral_finsetSum lemma with the existing integrability proof. Supply the nonzero Schwartz Lp exponent and use the renamed finite-sum integrability lemma.
- `AnalysisBase/HarmonicAnalysis/Cylinder/SourceNormalized/LineTrace/Marginal.lean` — Type the continuous Fourier phase explicitly before deriving strong measurability of its scalar action.
- `AnalysisBase/HarmonicAnalysis/Cylinder/SourceNormalized/Restriction.lean` — Use the pointwise unit norm of the circle elements representing the Fourier factors.
- `AnalysisBase/HarmonicAnalysis/Cylinder/SourceNormalized/Shear.lean` — Unfold the Fourier characters using the current namespaced formula so multiplicativity in the point variable simplifies.
- `AnalysisBase/HarmonicAnalysis/Cylinder/SourceNormalized/Words.lean` — Use `Finset.prod_le_prod₀` for the two-premise product bound on nonnegative real factors.
- `AnalysisBase/HarmonicAnalysis/Cylinder/Trilinear/EnnEstimate.lean` — State the fibre seminorm bridge under a.e. strong measurability and obtain it and seminorm finiteness from MemLp in downstream bridges.
- `AnalysisBase/HarmonicAnalysis/Cylinder/Trilinear/FiberNorm.lean` — Use the revised MemLp characterization and prove unconditional shift invariance using forward and inverse measure-preserving translations.
- `AnalysisBase/HarmonicAnalysis/Cylinder/Weighted/CoeffSq.lean` — Supply a.e. strong measurability of the weighted coefficient field and the Fourier transform to the squared seminorm identity.
- `AnalysisBase/HarmonicAnalysis/Cylinder/Weighted/CoeffSqMinkowski.lean` — Use the current seminorm triangle inequality signature.
- `AnalysisBase/HarmonicAnalysis/Cylinder/Weighted/Space.lean` — Use current seminorm triangle and zero criteria.
- `AnalysisBase/HarmonicAnalysis/DiscreteConvolution.lean` — Use the renamed finite-sum limit lemma.
- `AnalysisBase/HarmonicAnalysis/FourierPlancherelL1L2.lean` — Specify Fourier and distribution maps explicitly to reduce elaboration cost.
- `AnalysisBase/HarmonicAnalysis/GevreyGaussianSchwartz.lean` — Apply the exponential derivative rule directly to avoid a composition mismatch.
- `AnalysisBase/HarmonicAnalysis/ProductL2TensorDensity.lean` — Use the current MemLp characterization and the renamed semiring difference field.
- `AnalysisBase/LinearAlgebra/MultilinearBasisBounds.lean` — Use the current finite-sum or finite-product continuity and limit lemma names. Use current finite-sum norm lemmas and obtain measurability from basis evaluations.
- `AnalysisBase/MeasureTheory/Function/LpDominatedConvergence.lean` — Expand composed limits and supply measurability for the eLpNorm formula.

## Selected files

- `AnalysisBase/Analysis/ContDiffClosure.lean`
- `AnalysisBase/Analysis/MultilinearBasisBound.lean`
- `AnalysisBase/Analysis/PolyExpSharp.lean`
- `AnalysisBase/Analysis/QuadraticClosure.lean`
- `AnalysisBase/Analysis/RunningSup.lean`
- `AnalysisBase/Continuation/BootstrapClosure.lean`
- `AnalysisBase/Continuation/BootstrapClosureTwo.lean`
- `AnalysisBase/FunctionSpaces/DriftWindowIntegral.lean`
- `AnalysisBase/FunctionSpaces/FinsetInterpolation.lean`
- `AnalysisBase/FunctionSpaces/GevreyGaussianScalar.lean`
- `AnalysisBase/FunctionSpaces/GevreyScalarInequalities.lean`
- `AnalysisBase/FunctionSpaces/LipschitzTailDecay.lean`
- `AnalysisBase/FunctionSpaces/OneDimIntegralEstimates.lean`
- `AnalysisBase/FunctionSpaces/WeightedL2Pointwise.lean`
- `AnalysisBase/FunctionalAnalysis/AbstractODE/HilbertEnergyIdentity.lean`
- `AnalysisBase/Geometry/CoordinatePartials.lean`
- `AnalysisBase/Geometry/Euclidean.lean`
- `AnalysisBase/Geometry/PeriodicBox.lean`
- `AnalysisBase/Geometry/PeriodicBoxIntegral.lean`
- `AnalysisBase/Geometry/PeriodicBoxTranslation.lean`
- `AnalysisBase/HarmonicAnalysis/ApproximateIdentity.lean`
- `AnalysisBase/HarmonicAnalysis/ApproximateIdentityL2.lean`
- `AnalysisBase/HarmonicAnalysis/ConvolutionLp.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/Internal/CountLp.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/Internal/EuclideanVelocity.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/Internal/TensorTransport.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/Internal/TorusBox.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/MixedL2.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/Multiplier/Bracket.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/Multiplier/CLM.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/Multiplier/LatticeSum.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/Multiplier/Realize.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/Multiplier/Weight.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/Plancherel/CoeffIntegral.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/Plancherel/Identities.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/Plancherel/Slice.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/Plancherel/TensorAssembly.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/Plancherel/TorusFactor.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/Plancherel/Transform.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/Plancherel/VelocityFactor.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/SourceNormalized/Coefficient.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/SourceNormalized/EtaDeriv.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/SourceNormalized/Extensionality.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/SourceNormalized/FrequencyLine.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/SourceNormalized/FtEquiv.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/SourceNormalized/LineTrace/Marginal.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/SourceNormalized/Pairing.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/SourceNormalized/Restriction.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/SourceNormalized/Shear.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/SourceNormalized/VelocityMoments.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/SourceNormalized/Words.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/Trilinear/EnnEstimate.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/Trilinear/Estimate.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/Trilinear/FiberNorm.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/Trilinear/FieldBound.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/Trilinear/MixedHomogeneity.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/Type.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/Weighted/CoeffSq.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/Weighted/CoeffSqMinkowski.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/Weighted/FrequencySplit.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/Weighted/Gevrey.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/Weighted/GevreyConvolution.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/Weighted/Interp.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/Weighted/Sobolev.lean`
- `AnalysisBase/HarmonicAnalysis/Cylinder/Weighted/Space.lean`
- `AnalysisBase/HarmonicAnalysis/DiscreteConvolution.lean`
- `AnalysisBase/HarmonicAnalysis/FourierConvolutionL1.lean`
- `AnalysisBase/HarmonicAnalysis/FourierPlancherelL1L2.lean`
- `AnalysisBase/HarmonicAnalysis/GaussProfile.lean`
- `AnalysisBase/HarmonicAnalysis/GaussianSchwartz.lean`
- `AnalysisBase/HarmonicAnalysis/GevreyGaussianSchwartz.lean`
- `AnalysisBase/HarmonicAnalysis/ProductL2TensorDensity.lean`
- `AnalysisBase/HarmonicAnalysis/TemperateCalculus.lean`
- `AnalysisBase/LinearAlgebra/MultilinearBasisBounds.lean`
- `AnalysisBase/MeasureTheory/Function/LpDominatedConvergence.lean`
