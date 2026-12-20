import Coelestis.Spectroscopy.KuboFiniteWindowIntegrability

/-! Contract check for the finite-window Kubo kernel integrability theorem. -/

set_option autoImplicit false
open MeasureTheory
open Complex
open scoped ComplexConjugate
namespace Coelestis.Spectroscopy

#check demodulated_dipole_kernel_integrable_of_bound

example {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure (Ω × (ℝ × ℝ))) [IsFiniteMeasure μ]
    (D : Ω → ℝ → ℂ) (ν B : ℝ)
    (hMeas : AEStronglyMeasurable (fun p : Ω × (ℝ × ℝ) =>
      demodulatedDipole D ν p.1 p.2.1 * conj (demodulatedDipole D ν p.1 p.2.2)) μ)
    (hBound : ∀ᵐ p ∂μ, ‖demodulatedDipole D ν p.1 p.2.1 *
      conj (demodulatedDipole D ν p.1 p.2.2)‖ ≤ B) :
    Integrable (fun p : Ω × (ℝ × ℝ) =>
      demodulatedDipole D ν p.1 p.2.1 * conj (demodulatedDipole D ν p.1 p.2.2)) μ := by
  exact demodulated_dipole_kernel_integrable_of_bound μ D ν B hMeas hBound

end Coelestis.Spectroscopy
