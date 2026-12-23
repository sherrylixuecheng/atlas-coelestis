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

/-- Mixed spectrum: weight `2` at the massless point and weight `1` at `s = 5`. Known answer:
both the kernel limit and the pole weight equal the massless weight `2`. -/
example : Tendsto (fun n : ℕ => ∫ s : ℝ≥0, 1 / (1 + ((n : ℝ) + 1) * (s : ℝ))
      ∂(Measure.dirac 0 + Measure.dirac 0 + Measure.dirac 5)) atTop (𝓝 2) ∧
    Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * ∫ s : ℝ≥0, (((n : ℝ) + 1)⁻¹ + (s : ℝ))⁻¹
      ∂(Measure.dirac 0 + Measure.dirac 0 + Measure.dirac 5)) atTop (𝓝 2) := by
  have hw : (Measure.dirac (0 : ℝ≥0) + Measure.dirac 0 + Measure.dirac 5).real {0} = 2 := by
    simp [Measure.real, Measure.add_apply]
    norm_num
  have h1 := massless_kernel_limit (Measure.dirac (0 : ℝ≥0) + Measure.dirac 0 + Measure.dirac 5)
  have h2 := massless_pole_weight (Measure.dirac (0 : ℝ≥0) + Measure.dirac 0 + Measure.dirac 5)
  rw [hw] at h1 h2
  exact ⟨h1, h2⟩

end Coelestis.QuantumFieldTheory
