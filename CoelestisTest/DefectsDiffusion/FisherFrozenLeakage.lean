import Coelestis.DefectsDiffusion.FisherFrozenLeakage

/-! Non-vacuity and known-answer checks. -/
set_option autoImplicit false

namespace Coelestis.DefectsDiffusion

example : fisherFrozenBulk 1 1 2 0 = 2 := by
  simp [fisherFrozenBulk, erf]

example : ∃ D t : ℝ, 0 < D ∧ 0 < t ∧
    -D * deriv (fisherFrozenBulk D t 1) 0 = 1 / Real.sqrt Real.pi := by
  refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
  rw [fisher_frozen_wall_flux (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)]
  simp

/-- The Fisher decay constant for `D = t = δ = D_b = 1`: `k = √(2/√π)`. -/
private noncomputable def kF : ℝ := Real.sqrt (2 * 1 / (Real.sqrt Real.pi * Real.sqrt (1 * 1) * (1 * 1)))

private theorem kF_sq : kF ^ 2 = 2 / Real.sqrt Real.pi := by
  rw [kF, Real.sq_sqrt (by positivity)]
  simp

/-- The hypotheses of DD-09.3 hold together: the exponential profile `C(x) = e^{−k x}` with
`C(0) = 1` decays, and `C'' = k² C = 2 C/√π` is the frozen-slab balance with the erfc wall flux
`C/√π`. The theorem returns the same profile and its log slope. -/
example : ∀ x, Real.exp (-kF * x) = 1 * Real.exp (-kF * x) ∧
    Real.log (Real.exp (-kF * x)) = Real.log 1 - kF * x :=
  fisher_frozen_slab_profile (D := 1) (t := 1) (δ := 1) (Db := 1) (C₀ := 1)
    one_pos one_pos one_pos one_pos one_pos (fun x => Real.exp (-kF * x))
    (fun x => -kF * Real.exp (-kF * x))
    (fun x => (((hasDerivAt_id' x).const_mul (-kF)).exp).congr_deriv (by ring))
    (fun x => by
      rw [fisher_frozen_wall_flux one_pos one_pos]
      have h := (((hasDerivAt_id' x).const_mul (-kF)).exp).const_mul (-kF)
      convert h using 1
      rw [show (2 : ℝ) * (1 * Real.exp (-kF * x) / (Real.sqrt Real.pi * Real.sqrt (1 * 1))) /
          (1 * 1) = kF ^ 2 * Real.exp (-kF * x) by rw [kF_sq]; simp; ring]
      ring)
    (by simp)
    (by
      have hk : 0 < kF := Real.sqrt_pos.2 (by positivity)
      have := Real.tendsto_exp_atBot.comp
        (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hk))
      simpa [Function.comp_def] using this)

end Coelestis.DefectsDiffusion
