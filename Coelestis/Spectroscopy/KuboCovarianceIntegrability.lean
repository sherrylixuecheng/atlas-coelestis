import Mathlib

/-! Restricted analytic foundation for Kubo covariance envelopes.

Human route: Kubo linear-response correlation functions; see
https://faculty.washington.edu/gdrobny/Lecture553_24_11.pdf.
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
    change Real.exp (γ * u) = Real.exp (-γ * |u|)
    have hu' : u ≤ 0 := hu
    rw [abs_of_nonpos hu']
    ring_nf
  · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hγ) 0).congr_fun ?_ measurableSet_Ioi
    intro u hu
    change Real.exp (-γ * u) = Real.exp (-γ * |u|)
    have hu' : 0 < u := hu
    rw [abs_of_pos hu']

end Coelestis.Spectroscopy
