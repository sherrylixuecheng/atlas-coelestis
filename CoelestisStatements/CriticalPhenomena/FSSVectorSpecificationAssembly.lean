import CoelestisStatements.CriticalPhenomena.FSSInfiniteVolumeBoxDLR
import CoelestisStatements.CriticalPhenomena.FSSVectorBoxEnergyAssembly
import GibbsMeasure.Potential.FiniteReference

/-!
# CP-18 · The vector-spin DLR specification

The finite-volume reference kernel pushes the product spin prior through the
same interior update as the FSS box kernel. The vector Hamiltonian identity
therefore identifies the two Boltzmann factors. The existing positive FSS
partition function supplies admissibility for the vendored finite-range
specification with the pushed single-spin prior.

The resulting specification evaluates each Borel event by the FSS kernel of
its indicator. Consequently any probability law obeying the FSS bounded
measurable DLR equations is a Gibbs measure for that specification.

Catalogue family CP-18. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory MeasureTheory.GibbsMeasure
open scoped ENNReal

namespace Coelestis.CriticalPhenomena

/-- The vector FSS box kernel induces a specification in the vendored Gibbs
interface, and the FSS DLR identity makes a probability law Gibbs for it. -/
theorem fssIV_exists_vectorSpecification {d N : ℕ} {S : Type*} [MeasurableSpace S]
    (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (β : ℝ) :
    ∃ γ : Specification (Fin d → ℤ) (Fin N → Set.Icc (-1 : ℝ) 1),
      (∀ (Λ : Finset (Fin d → ℤ)) (η : fssIVConfig d N) (A : Set (fssIVConfig d N)),
        MeasurableSet A → (γ Λ η A).toReal = fssIVBoxKernel μ₀ σ β Λ (A.indicator 1) η) ∧
      ∀ μ : Measure (fssIVConfig d N), IsProbabilityMeasure μ →
        (∀ (Λ : Finset (Fin d → ℤ)) (F : fssIVConfig d N → ℝ), Measurable F →
          ∀ C : ℝ, (∀ ω, |F ω| ≤ C) →
          (∫ ω, F ω ∂μ) = ∫ ω, fssIVBoxKernel μ₀ σ β Λ F ω ∂μ) →
        γ.IsGibbsMeasure μ := by
  sorry

end Coelestis.CriticalPhenomena
