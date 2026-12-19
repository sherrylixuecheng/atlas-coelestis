import Coelestis.MaterialsResponse.LandauLongitudinalModes

open Coelestis.MaterialsResponse

example : (∫ k : ℝ in (-2 : ℝ)..2, 4 - k^2) = 32 / 3 := by
  have h : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hMode := landau_longitudinal_mode 4 (by norm_num)
  rw [h] at hMode
  convert hMode using 1 <;> norm_num
