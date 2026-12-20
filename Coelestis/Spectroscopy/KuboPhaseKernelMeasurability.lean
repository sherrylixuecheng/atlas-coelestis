import Coelestis.Spectroscopy.KuboFiniteWindowIntegrability
import Coelestis.Spectroscopy.KuboDipoleCorrelation

/-! Restricted measurable-phase kernel foundation for SP-13. -/

set_option autoImplicit false
open MeasureTheory
namespace Coelestis.Spectroscopy

theorem kubo_phase_kernel_integrable_of_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure (Ω × (ℝ × ℝ))) [IsFiniteMeasure μ]
    (X : Ω → ℝ → ℝ) (ω₀ ν : ℝ)
    (hMeas : AEStronglyMeasurable (fun p : Ω × (ℝ × ℝ) =>
      demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.1 *
        conj (demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.2)) μ) :
    Integrable (fun p : Ω × (ℝ × ℝ) =>
      demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.1 *
        conj (demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.2)) μ := by
  apply demodulated_dipole_kernel_integrable_of_bound μ
    (kuboPhaseDipole X ω₀) ν 1 hMeas
  filter_upwards with p
  simp [demodulatedDipole, kuboPhaseDipole, Complex.norm_exp]

end Coelestis.Spectroscopy
