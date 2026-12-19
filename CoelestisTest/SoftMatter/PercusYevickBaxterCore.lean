import Coelestis.SoftMatter.PercusYevickBaxterCore

/-! # Zero-density Baxter coefficients and direct correlation. -/
set_option autoImplicit false
namespace Coelestis.SoftMatter

example : (1 : ℝ) = (1 + 2 * 0) / (1 - 0) ^ 2 ∧ (0 : ℝ) = -(3 * 0) / (2 * (1 - 0) ^ 2) :=
  percusYevick_baxter_coefficients 0 1 0 (by norm_num) (by norm_num) (by norm_num)

example : percusYevickCore 0 (1 / 2) = -1 := by norm_num [percusYevickCore]

end Coelestis.SoftMatter
