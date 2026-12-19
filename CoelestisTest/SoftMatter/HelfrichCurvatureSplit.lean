import Coelestis.SoftMatter.HelfrichCurvatureSplit

/-! Concrete checks for the isotropic curvature energy and helfrich splitting model. -/

set_option autoImplicit false

namespace Coelestis.SoftMatter

example : 2 * ((0 : ℝ) ^ 2 + 3 ^ 2) + 5 * 0 * 3 - 4 * (0 + 3) = 6 := by
  have h := helfrich_curvature_polynomial 2 5 (-4) 0 3 (by norm_num)
  norm_num at h ⊢

end Coelestis.SoftMatter
