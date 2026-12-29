import Coelestis.Plasma.LorentzianInverseTimeDamping

/-!
# PL-08 · Inverse-time density response test

Use the strictly positive free input `1 / (1 + |t|)`, with unit damping
and unit oscillation frequency. The weighted response is bounded by
three at time two.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

private noncomputable def inverseTimeInput (s : ℝ) : ℂ :=
  ((1 + |s|)⁻¹ : ℝ)

example : 3 * ‖lorentzianCausalDensityResponse 1 1 inverseTimeInput 2‖ ≤ 3 := by
  have hg : Continuous inverseTimeInput := by
    unfold inverseTimeInput
    exact Complex.continuous_ofReal.comp
      ((continuous_const.add continuous_abs).inv₀
        (fun s => (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg s)).ne'))
  have hinput : ∀ s ∈ Set.Icc (0 : ℝ) 2, (1 + s) * ‖inverseTimeInput s‖ ≤ 1 := by
    intro s hs
    have hpos : 0 < 1 + |s| := by positivity
    have hne : 1 + s ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one hs.1).ne'
    rw [inverseTimeInput, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
      abs_of_nonneg hs.1, mul_inv_cancel₀ hne]
  have h := lorentzian_causal_density_inverse_time 1 1 1
    (by norm_num) (by norm_num) inverseTimeInput hg 2 (by norm_num) hinput
  norm_num at h ⊢
  exact h

example : lorentzianCausalDensityResponse 1 1 inverseTimeInput 0 = 1 := by
  simp [lorentzianCausalDensityResponse, inverseTimeInput]

end Coelestis.Plasma
