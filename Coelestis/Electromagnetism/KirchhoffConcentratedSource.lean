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
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hClose⟩ := Metric.continuousAt_iff.mp hu (ε / 2) (by positivity)
  filter_upwards [hr.eventually (gt_mem_nhds hδ)] with n hn
  letI : IsProbabilityMeasure (μ n) := hProbability n
  have hPoint : ∀ᵐ x ∂μ n, ‖u x - u x₀‖ ≤ ε / 2 := by
    filter_upwards [hSupport n] with x hx
    have h := hClose (hx.trans_lt hn)
    exact le_of_lt (by simpa only [dist_eq_norm] using h)
  have hBound := norm_integral_le_of_norm_le_const (μ := μ n) hPoint
  have hMass : (μ n).real Set.univ = 1 := by simp [Measure.real]
  simp only [integral_sub (hInt n) (integrable_const (u x₀)), integral_const,
    hMass, one_smul, mul_one] at hBound
  exact (by simpa only [dist_eq_norm] using hBound.trans_lt (half_lt_self hε))

end Coelestis.Electromagnetism
