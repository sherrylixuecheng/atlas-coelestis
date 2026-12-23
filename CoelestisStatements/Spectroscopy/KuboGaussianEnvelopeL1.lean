import CoelestisStatements.Spectroscopy.KuboCovarianceIntegrability

/-!
# SP-13 · L1 Gaussian Kubo envelope

For nonzero modulation strength and positive correlation time, the explicit
Gaussian Kubo envelope has an exponential tail and is integrable on the full
lag axis. This is an analytic statement only and makes no measurability claim
about a stochastic process.
-/

set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate
namespace Coelestis.Spectroscopy

theorem kubo_gaussian_envelope_integrable (Δ τ ω₀ : ℝ)
    (hΔ : Δ ≠ 0) (hτ : 0 < τ) :
    Integrable (fun u : ℝ =>
      Complex.exp (Complex.I * (↑(ω₀ * u) : ℂ)) *
        (Real.exp (-(Δ ^ 2 * τ ^ 2 *
          (Real.exp (-|u| / τ) + |u| / τ - 1))) : ℂ)) := by
  sorry

end Coelestis.Spectroscopy
