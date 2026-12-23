import Coelestis.Elasticity.PeierlsSampledMisfit

/-! EA-10 · A nonzero sine potential at the center and a zero-amplitude sampled profile. -/

set_option autoImplicit false

namespace Coelestis.Elasticity

example : pnCoreMisfit 1 1 3 0 = 6 := by
  have h : 2 * Real.pi * pnDisregistry 1 1 0 / 1 = Real.pi := by
    simp [pnDisregistry]
    ring
  rw [pnCoreMisfit, h, Real.cos_pi]
  norm_num

example (x : ℝ) : pnSampledMisfit 1 1 0 x = 0 := by
  rw [pn_sampled_misfit_profile 1 1 0 x (by norm_num) (by norm_num)]
  simp

/-! EA-54 tests with nonzero amplitude `U`. -/

/-- Known answer through `pn_core_misfit_lorentzian`: with `b = w = 1` and `U = 3`, the misfit
at `y = 2` is `2π · 3 · 1/(π (1 + 4)) = 6/5`. -/
example : pnCoreMisfit 1 1 3 2 = 6 / 5 := by
  have h := pn_core_misfit_lorentzian 1 1 3 2 (by norm_num) (by norm_num)
  rw [pnLorentzianSlope, ← Complex.ofReal_mul] at h
  rw [Complex.ofReal_injective h]
  field_simp [Real.pi_ne_zero]
  ring

private lemma unit_ratio_lt_one : pnSamplingRatio 1 1 < 1 := by
  rw [pnSamplingRatio, Real.exp_lt_one_iff]
  have := Real.pi_pos
  linarith

/-- Known answer: at offset `0` with `b = w = U = 1` and `q = exp(-2π)`, the sampled misfit is
`2π (1 + q)/(1 - q)`, a nonzero lattice energy. -/
example : pnSampledMisfit 1 1 1 0 =
    2 * Real.pi * (1 + pnSamplingRatio 1 1) / (1 - pnSamplingRatio 1 1) := by
  rw [pn_sampled_misfit_profile 1 1 1 0 (by norm_num) (by norm_num), pnSamplingDenom]
  have hq := unit_ratio_lt_one
  have hne : 1 - pnSamplingRatio 1 1 ≠ 0 := by linarith
  have hne2 : 1 - 2 * pnSamplingRatio 1 1 * 1 + pnSamplingRatio 1 1 ^ 2 ≠ 0 := by
    have : 1 - 2 * pnSamplingRatio 1 1 * 1 + pnSamplingRatio 1 1 ^ 2 =
      (1 - pnSamplingRatio 1 1) ^ 2 := by ring
    rw [this]; exact pow_ne_zero 2 hne
  simp only [mul_zero, Real.cos_zero]
  generalize pnSamplingRatio 1 1 = q at *
  rw [div_eq_div_iff hne2 hne]
  ring

/-- Non-vacuity of `pn_sampled_misfit_stress` for a nonzero amplitude: `q = exp(-2π) ≤ 1/2`. -/
example (x : ℝ) : ∃ σ : ℝ, HasDerivAt (pnSampledMisfit 1 1 1) σ x ∧
    |σ| ≤ 32 * |2 * Real.pi * (1 / 1) * 1| * (2 * Real.pi / 1) * pnSamplingRatio 1 1 := by
  refine pn_sampled_misfit_stress 1 1 1 x (by norm_num) (by norm_num) ?_
  rw [pnSamplingRatio]
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hle : Real.exp (-(2 * Real.pi * 1 / 1)) ≤ (Real.exp 1)⁻¹ := by
    rw [← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have := Real.pi_gt_three
    linarith
  calc Real.exp (-(2 * Real.pi * 1 / 1)) ≤ (Real.exp 1)⁻¹ := hle
    _ ≤ 1 / 2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h2

end Coelestis.Elasticity
