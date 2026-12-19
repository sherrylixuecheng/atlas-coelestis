import Mathlib

/-!
# EL-10 · Evaluation of a concentrated unit source in Green's identity

A normalized source supported in a shrinking ball pairs with a continuous
field in the limit as point evaluation. This replaces the regular source
volume term by a point value when it is represented by such measures.
Construction of the outgoing Helmholtz Green function and convergence
of the associated boundary fluxes remain separate.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open Filter MeasureTheory
open scoped Topology

/-- A unit source inside a shrinking radius converges against any field
continuous at the source point, under integrability against each source. -/
theorem kirchhoff_concentrated_source_limit
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (x₀ : X) (u : X → ℂ) (hu : ContinuousAt u x₀)
    (μ : ℕ → Measure X) (hProbability : ∀ n, IsProbabilityMeasure (μ n))
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hSupport : ∀ n, ∀ᵐ x ∂μ n, dist x x₀ ≤ r n)
    (hInt : ∀ n, Integrable u (μ n)) :
    Tendsto (fun n => ∫ x, u x ∂μ n) atTop (𝓝 (u x₀)) := by
  sorry

end Coelestis.Electromagnetism
