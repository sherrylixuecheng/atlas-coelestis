import Coelestis.SoftMatter.FloryVariationalScaling

/-! Concrete checks for the flory stationary radius model. -/

set_option autoImplicit false

namespace Coelestis.SoftMatter

example : deriv (fun x : ℝ => (1 : ℝ) * x ^ 2 / 1 + 2 * 1 ^ 2 / x ^ 1) 1 = 0 := by
  apply (flory_stationary_radius 1 2 1 1 0 (by norm_num) (by norm_num) (by norm_num)).2
  norm_num

-- D = 1, a = N = 1, b = 2: the minimizer is 1, and radius 2 costs more.
example : (1 : ℝ) ^ 2 + 2 / 1 < 2 ^ 2 + 2 / 2 := by
  have h := flory_global_minimum 1 2 1 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  have hh := h 2 (by norm_num) (by norm_num)
  simpa only [one_pow, div_one, show (1 : ℝ) + 2 = 3 by norm_num] using hh

end Coelestis.SoftMatter
