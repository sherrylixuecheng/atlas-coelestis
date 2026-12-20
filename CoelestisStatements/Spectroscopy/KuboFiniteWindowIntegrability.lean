import CoelestisStatements.Spectroscopy.RectangularLagReduction
import Mathlib

/-!
# SP-13 · A bounded finite-window demodulated kernel is integrable

On any finite product measure, explicit almost-everywhere strong
measurability and an integrable constant bound imply the joint integrability
hypothesis used by the rectangular-lag periodogram identities. The bound and
measurability are supplied assumptions, not consequences of Gaussian phase
statistics.
-/

set_option autoImplicit false
open Complex MeasureTheory Set Filter
open scoped ComplexConjugate Topology
namespace Coelestis.Spectroscopy

theorem demodulated_dipole_kernel_integrable_of_bound
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure (Ω × (ℝ × ℝ))) [IsFiniteMeasure μ]
    (D : Ω → ℝ → ℂ) (ν : ℝ) (B : ℝ)
    (hMeas : AEStronglyMeasurable (fun p : Ω × (ℝ × ℝ) =>
      demodulatedDipole D ν p.1 p.2.1 * conj (demodulatedDipole D ν p.1 p.2.2)) μ)
    (hBound : ∀ᵐ p ∂μ, ‖demodulatedDipole D ν p.1 p.2.1 *
      conj (demodulatedDipole D ν p.1 p.2.2)‖ ≤ B) :
    Integrable (fun p : Ω × (ℝ × ℝ) =>
      demodulatedDipole D ν p.1 p.2.1 * conj (demodulatedDipole D ν p.1 p.2.2)) μ := by
  exact Integrable.of_bound hMeas B hBound

end Coelestis.Spectroscopy
