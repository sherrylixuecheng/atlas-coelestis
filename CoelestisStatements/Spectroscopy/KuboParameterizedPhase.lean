import CoelestisStatements.Spectroscopy.KuboPhaseKernelMeasurability

/-!
# SP-13 · Parameterized measurable Kubo phase

The accumulated interval integral is represented by an explicitly measurable
map `A`. The finite-window kernel measurability hypothesis is retained
explicitly, since pathwise interval integrability alone does not provide it.
-/

set_option autoImplicit false
open MeasureTheory
namespace Coelestis.Spectroscopy

theorem kubo_parameterized_phase_kernel_integrable
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure (Ω × (ℝ × ℝ))) [IsFiniteMeasure μ]
    (X : Ω → ℝ → ℝ) (A : Ω × ℝ → ℝ) (ω₀ ν : ℝ)
    (hAmeas : Measurable A)
    (hAeq : ∀ ω t, A (ω, t) = ∫ u in (0 : ℝ)..t, X ω u)
    (hKernelMeas : AEStronglyMeasurable (fun p : Ω × (ℝ × ℝ) =>
      demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.1 *
        conj (demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.2)) μ) :
    Integrable (fun p : Ω × (ℝ × ℝ) =>
      demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.1 *
        conj (demodulatedDipole (kuboPhaseDipole X ω₀) ν p.1 p.2.2)) μ := by
  exact kubo_phase_kernel_integrable_of_measurable μ X ω₀ ν hKernelMeas

end Coelestis.Spectroscopy
