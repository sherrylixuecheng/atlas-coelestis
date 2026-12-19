import Coelestis.SoftMatter.MaierSaupeCoexistence

/-! PS-14 · Uniform orientation and the coefficients from the second and third moments. -/
set_option autoImplicit false
namespace Coelestis.SoftMatter

example : maierSaupeAngularZ 0 = 1 := by
  norm_num [maierSaupeAngularZ, intervalIntegral.integral_const]

example : ((1 : ℝ) / 5) / 2 = 1 / 10 ∧ ((2 : ℝ) / 35) / 6 = 1 / 105 := by norm_num

example : Real.log (maierSaupeAngularZ 10) ≤ 10 :=
  maierSaupe_logZ_le 10 (by norm_num)

end Coelestis.SoftMatter
