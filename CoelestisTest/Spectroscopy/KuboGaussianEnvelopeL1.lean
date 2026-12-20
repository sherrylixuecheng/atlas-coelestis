import Coelestis.Spectroscopy.KuboGaussianEnvelopeL1

/-! Contract check for the explicit Gaussian Kubo envelope L1 theorem. -/

set_option autoImplicit false
open MeasureTheory
namespace Coelestis.Spectroscopy

#check kubo_gaussian_envelope_integrable

example (Δ τ ω₀ : ℝ) (hΔ : Δ ≠ 0) (hτ : 0 < τ) :
    Integrable (fun u : ℝ =>
      Complex.exp (Complex.I * (↑(ω₀ * u) : ℂ)) *
        (Real.exp (-(Δ ^ 2 * τ ^ 2 *
          (Real.exp (-|u| / τ) + |u| / τ - 1))) : ℂ)) := by
  exact kubo_gaussian_envelope_integrable Δ τ ω₀ hΔ hτ

end Coelestis.Spectroscopy
