import Coelestis.AdvancedQuantum.AharonovBohmHalfFluxRegular

/-! Non-vacuity witness and known answers for the half-flux regular radial solution. -/

set_option autoImplicit false

open Set Complex

namespace Coelestis.AdvancedQuantum

/-- The hypotheses of `ab_half_flux_regular_unique` hold together: `r^{−1/2} sin r` at `k = 1`. -/
example :
    let f : ℝ → ℝ := fun x => x ^ (-(1 / 2) : ℝ) * Real.sin (1 * x)
    (∀ r, 0 < r → DifferentiableAt ℝ f r) ∧
    (∀ r, 0 < r → DifferentiableAt ℝ (deriv f) r) ∧
    (∀ r, 0 < r → abRadialKinetic (1 / 2) f r = (1 : ℝ) ^ 2 * r ^ 2 * f r) ∧
    (∃ C, ∀ r, 0 < r → r ≤ 1 → |f r| ≤ C) := by
  intro f
  have hC : ContDiffOn ℝ 2 f (Ioi 0) := fun x hx =>
    ((Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx)).mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contDiffAt).contDiffWithinAt
  have hD : ContDiffOn ℝ 1 (deriv f) (Ioi 0) := hC.deriv_of_isOpen isOpen_Ioi (by norm_num)
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, ⟨1, fun r hr hr1 => ?_⟩⟩
  · exact (hC.differentiableOn (by norm_num) r hr).differentiableAt (isOpen_Ioi.mem_nhds hr)
  · exact (hD.differentiableOn (by norm_num) r hr).differentiableAt (isOpen_Ioi.mem_nhds hr)
  · have := ab_radial_half_order 1 hr
    simpa [f] using this
  · have hb := ab_radial_half_order_origin_bound 1 hr
    have hsq : r ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hr.le hr1 (by norm_num)
    simp only [f]
    simpa using hb.trans (by simpa using hsq)

/-- Known answers: the Hankel ratio at order `1/2` is `−1`, at order `0` it is `−i`, and the
half-flux character of channel `0` is their quotient `−i`. -/
example : abHankelRatio (1 / 2) = -1 ∧ abHankelRatio 0 = -I ∧ abPlanarCharacter (1 / 2) 0 = -I := by
  have h12 : abHankelRatio (1 / 2) = -1 := by
    unfold abHankelRatio
    rw [show (((Real.pi * (1 / 2 + 1 / 2)) : ℝ) : ℂ) = (Real.pi : ℂ) by push_cast; ring,
      neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have h0 : abHankelRatio 0 = -I := by
    unfold abHankelRatio
    rw [show (((Real.pi * (0 + 1 / 2)) : ℝ) : ℂ) = (Real.pi / 2 : ℂ) by push_cast; ring,
      neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
    rw [inv_I]
  refine ⟨h12, h0, ?_⟩
  have := abPlanarCharacter_eq_hankelRatio (1 / 2) 0
  rw [this]
  norm_num [h12, h0]

end Coelestis.AdvancedQuantum
