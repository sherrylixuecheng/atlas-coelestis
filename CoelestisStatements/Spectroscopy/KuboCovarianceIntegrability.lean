import Mathlib

/-!
# Restricted Kubo covariance integrability

An exponential covariance envelope with strictly positive dephasing rate is
integrable on the real lag axis. This analytic prerequisite is independent of
the stochastic assumptions used to identify a dipole correlation.
-/

set_option autoImplicit false
open MeasureTheory Set
namespace Coelestis.Spectroscopy

theorem kubo_covariance_envelope_integrable (γ : ℝ) (hγ : 0 < γ) :
    Integrable (fun u : ℝ => Real.exp (-γ * |u|)) := by
  sorry

end Coelestis.Spectroscopy
