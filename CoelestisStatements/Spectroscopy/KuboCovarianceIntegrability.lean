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
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  constructor
  · refine (integrableOn_exp_mul_Iic hγ 0).congr_fun ?_ measurableSet_Iic
    intro u hu
    have hu' : u ≤ 0 := le_of_lt_or_eq hu
    change Real.exp (γ * u) = Real.exp (-γ * |u|)
    rw [abs_of_nonpos hu']
    ring
  · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hγ) 0).congr_fun ?_ measurableSet_Ioi
    intro u hu
    change 0 < u at hu
    change Real.exp (-γ * u) = Real.exp (-γ * |u|)
    rw [abs_of_pos hu]

end Coelestis.Spectroscopy
