import Coelestis.AMOPhysics.SisyphusPhaseAverage

/-! Tests for AM-23 (`SisyphusPhaseAverage`): a known-answer check of the
pumping time, the exact sine moment, and a witness for
`sisyphus_continuous_phase_coefficients` at unit parameters, where the
continuous friction average is `3`. -/

set_option autoImplicit false
open Coelestis.AMOPhysics

/-- Known answer: the pumping time `9 / (2 Γ s)` at `Γ = 2`, `s = 1`. -/
example : sisyphusPumpingTime 2 1 = 9 / 4 := by
  norm_num [sisyphusPumpingTime]

example :
    (∫ x in (0 : ℝ)..Real.pi, 4 * (Real.sin x) ^ 2) / Real.pi = 2 := by
  rw [intervalIntegral.integral_const_mul, sisyphus_continuous_phase_moments.1]
  field_simp [Real.pi_ne_zero]
  <;> ring

/-- Witness at `ℏ = k = d = Γ = s = 1`: the continuous average of the
friction equals `3 ℏ k² d / Γ = 3`. -/
example :
    (∫ x in (0 : ℝ)..Real.pi,
      ((4 / 3) * (1 : ℝ) * 1 ^ 2 * 1 * 1 * sisyphusPumpingTime 1 1) * (Real.sin x) ^ 2) /
      Real.pi = 3 := by
  rw [(sisyphus_continuous_phase_coefficients 1 1 1 1 1 one_pos one_pos).1,
    (sisyphus_friction_diffusion 1 1 1 1 1 one_pos one_pos).1]
  norm_num
