import Mathlib

/-!
# QF-20 · Massless pole residue for a finite spectral measure

For a supplied finite positive measure on mass squares, the Euclidean
propagator at q=1/(n+1) multiplied by q converges to the atom at zero.
There is no discrete-spectrum or mass-gap assumption. This does not construct
the measure from Wightman functions or address subtracted propagators.
-/

open MeasureTheory Filter
open scoped Topology NNReal
set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory

/-- Inverse-momentum cutoff form of q/(q+s). -/
theorem massless_kernel_limit (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    Tendsto (fun n : ℕ => ∫ s : ℝ≥0, 1 / (1 + ((n : ℝ) + 1) * (s : ℝ)) ∂μ)
      atTop (𝓝 (μ.real {0})) := by
  sorry

/-- The residue formula applies to the full, possibly continuous spectral integral. -/
theorem massless_pole_weight (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ *
      ∫ s : ℝ≥0, (((n : ℝ) + 1)⁻¹ + (s : ℝ))⁻¹ ∂μ) atTop (𝓝 (μ.real {0})) := by
  sorry

end Coelestis.QuantumFieldTheory
