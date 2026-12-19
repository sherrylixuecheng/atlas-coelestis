import Mathlib

/-!
# Frozen wall leakage error for a linear concentration ramp (DD-09)

For the half-space diffusion memory law, an affine imposed wall
concentration C₀ + m t gives the Abel memory integral of its constant
derivative m. The frozen-wall estimate uses the instantaneous concentration
divided by √t. Evaluating the weakly singular integral shows exactly how
much leakage the frozen wall approximation loses for an increasing ramp
and gains for a decreasing ramp. The half-space memory law is supplied
as the flux model, with the common factor √(D/π) omitted.
-/

set_option autoImplicit false

namespace Coelestis.DefectsDiffusion

/-- The classical Abel integral of a constant input on a positive time interval. -/
theorem fisher_abel_constant (t m : ℝ) (ht : 0 < t) :
    (∫ s in (0 : ℝ)..t, m * (t - s) ^ (-(1 / 2 : ℝ))) = 2 * m * Real.sqrt t := by
  rw [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) t,
    sub_self, sub_zero]
  rw [integral_rpow (Or.inl (by norm_num))]
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num),
    sub_zero, ← Real.sqrt_eq_rpow]
  ring

/-- Exact memory correction to the instantaneous frozen-wall leakage for an affine wall history. -/
theorem fisher_wall_ramp_freezing_error (t C₀ m : ℝ) (ht : 0 < t) :
    (C₀ / Real.sqrt t + (∫ s in (0 : ℝ)..t, m * (t - s) ^ (-(1 / 2 : ℝ)))) -
      (C₀ + m * t) / Real.sqrt t = m * Real.sqrt t := by
  rw [fisher_abel_constant t m ht]
  have hs := Real.sq_sqrt ht.le
  have hs0 := (Real.sqrt_pos.2 ht).ne'
  field_simp [hs0]
  linear_combination m * hs

end Coelestis.DefectsDiffusion
