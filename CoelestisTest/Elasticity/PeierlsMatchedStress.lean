import Coelestis.Elasticity.PeierlsMatchedStress

/-! EA-10 · A positive matched potential and exponentially bounded stress at a concrete width. -/

set_option autoImplicit false

namespace Coelestis.Elasticity

example : pnMatchedAmplitude 1 (1 / Real.pi) 1 = 1 / 4 := by
  unfold pnMatchedAmplitude
  field_simp [Real.pi_ne_zero] <;> ring

example :
    Real.pi * pnSamplingRatio 1 (1 / Real.pi) / 2 ≤ pnPeierlsStress 1 (1 / Real.pi) 1 := by
  have hq : pnSamplingRatio 1 (1 / Real.pi) ≤ 1 / 2 := by
    have h : -(2 * Real.pi * (1 / Real.pi) / 1) = (-2 : ℝ) := by
      field_simp [Real.pi_ne_zero] <;> ring
    rw [pnSamplingRatio, h, Real.exp_neg]
    have he : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) he
  simpa using
    (pn_peierls_stress_exponential 1 (1 / Real.pi) 1 (by norm_num)
      (by positivity) (by norm_num) hq).1

end Coelestis.Elasticity
