import Coelestis.QuantumFieldTheory.MasslessPoleWeight

/-! Known-answer examples for QuantumFieldTheory/MasslessPoleWeight. -/
set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory
open MeasureTheory Filter
open scoped Topology NNReal

example : Tendsto (fun n : ℕ => ∫ s : ℝ≥0, 1 / (1 + ((n : ℝ) + 1) * (s : ℝ))
    ∂Measure.dirac 0) atTop (𝓝 1) := by
  simpa [Measure.real] using massless_kernel_limit (Measure.dirac (0 : ℝ≥0))

example : Tendsto (fun n : ℕ => ∫ s : ℝ≥0, 1 / (1 + ((n : ℝ) + 1) * (s : ℝ))
    ∂Measure.dirac 1) atTop (𝓝 0) := by
  simpa [Measure.real] using massless_kernel_limit (Measure.dirac (1 : ℝ≥0))

end Coelestis.QuantumFieldTheory
