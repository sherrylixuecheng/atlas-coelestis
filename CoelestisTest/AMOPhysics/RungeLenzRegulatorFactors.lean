import Coelestis.AMOPhysics.RungeLenzRegulatorFactors

open Coelestis.AMOPhysics

example : (1 : ℝ) ^ 2 / (Real.sqrt (2 ^ 2 + 1 ^ 2)) ^ 3 ≤ 1 / 2 ^ 3 := by
  simpa using (runge_lenz_regulator_factor_bound (δ := 2) (r := 2) (by norm_num) le_rfl 1 3).2

example : (0 : ℝ) ^ 2 / (Real.sqrt (2 ^ 2 + 0 ^ 2)) ^ 5 = 0 := by simp
