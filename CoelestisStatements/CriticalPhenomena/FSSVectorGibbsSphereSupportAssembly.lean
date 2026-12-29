import CoelestisStatements.CriticalPhenomena.FSSVectorSpecificationAssembly

/-!
# CP-18 · Unit-sphere support of vector-spin Gibbs laws

A unit-spin prior is supported on the unit sphere inside the ambient spin
cube. Resampling one site with the FSS kernel assigns zero mass to the
event that this site lies off the sphere, irrespective of the exterior
configuration. The Gibbs equation and countability of the lattice give
simultaneous sphere support at all sites for every Gibbs probability law.

Catalogue family CP-18. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace Coelestis.CriticalPhenomena

/-- The single-spin prior pushed into the spin cube is supported on its unit sphere. -/
theorem fssIV_singleSite_ae_unitSpin {N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) {σ : S → Fin N → ℝ} (hσm : Measurable σ)
    (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1) :
    ∀ᵐ u ∂fssIVSingleSite μ₀ σ, ∑ k, (u k : ℝ) ^ 2 = 1 := by
  sorry

/-- For a specification realizing the FSS box kernels, every Gibbs probability
law is supported on unit spins simultaneously at all sites. -/
theorem fssIV_vectorGibbs_ae_unitSpin {d N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hUnit : ∀ s, ∑ k, σ s k ^ 2 = 1)
    (β : ℝ) (γ : Specification (Fin d → ℤ) (Fin N → Set.Icc (-1 : ℝ) 1))
    (hKernel : ∀ (Λ : Finset (Fin d → ℤ)) (η : fssIVConfig d N)
      (A : Set (fssIVConfig d N)), MeasurableSet A →
        (γ Λ η A).toReal = fssIVBoxKernel μ₀ σ β Λ (A.indicator 1) η)
    (μ : Measure (fssIVConfig d N)) [IsProbabilityMeasure μ] (hGibbs : γ.IsGibbsMeasure μ) :
    ∀ᵐ ω ∂μ, ∀ z, ∑ k, (ω z k : ℝ) ^ 2 = 1 := by
  sorry

end Coelestis.CriticalPhenomena
