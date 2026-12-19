import Coelestis.SoftMatter.MaierSaupeAngularMoments

/-! Concrete checks for the continuum maier–saupe orientational moments model. -/

set_option autoImplicit false

namespace Coelestis.SoftMatter

example : (∫ x in (-1 : ℝ)..1, (((3 * x ^ 2 - 1) / 2) ^ 3) / 2) > 0 := by
  rw [maierSaupe_isotropic_moments.2.2]
  norm_num

end Coelestis.SoftMatter
