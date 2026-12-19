import Coelestis.AdvancedQuantum.AharonovBohmHalfFluxRadial

/-! Known answers for the two half-flux angular channels and an explicit radial wave. -/

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

example :
    abPolarKinetic (1 / 2) (fun _ => abRingMode 0) 1 0 = 1 / 4 ∧
    abPolarKinetic (1 / 2) (fun _ => abRingMode 1) 1 0 = 1 / 4 := by
  have hderiv : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 := by
    funext r
    exact deriv_const r 1
  have hmode (m : ℤ) : abRingMode m 0 = 1 := by simp [abRingMode]
  have h (m : ℤ) :
      abPolarKinetic (1 / 2) (fun _ => abRingMode m) 1 0 =
        ((((m : ℝ) - 1 / 2) ^ 2 : ℝ) : ℂ) := by
    have hm := ab_polar_separation (1 / 2) m (fun _ => 1) 1 0
      (Filter.Eventually.of_forall fun _ => differentiableAt_const _) (by simp)
    simpa only [Complex.ofReal_one, one_mul, hderiv, deriv_const, mul_zero, neg_zero,
      sub_zero, zero_add, mul_one, hmode] using hm
  constructor
  · have hm := h 0
    norm_num at hm
    exact hm
  · have hm := h 1
    norm_num at hm
    exact hm

example :
    abRadialKinetic (1 / 2) (fun x => x ^ (-(1 / 2) : ℝ) * Real.sin ((Real.pi / 2) * x)) 1 =
      (Real.pi / 2) ^ 2 := by
  simpa [Real.sin_pi_div_two] using
    ab_radial_half_order (Real.pi / 2) (r := 1) (by norm_num)

example :
    abPolarKinetic (1 / 2)
      (fun x t => ((x ^ (-(1 / 2) : ℝ) * Real.sin ((Real.pi / 2) * x) : ℝ) : ℂ) *
        abRingMode 1 t) 1 0 = (((Real.pi / 2) ^ 2 : ℝ) : ℂ) := by
  simpa [abRingMode, Real.sin_pi_div_two] using
    ab_half_flux_polar_mode 1 (Or.inr rfl) (Real.pi / 2) (r := 1) (by norm_num) 0

end Coelestis.AdvancedQuantum
