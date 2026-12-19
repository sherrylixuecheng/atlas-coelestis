import Coelestis.SoftMatter.OnsagerIsotropicKernel

/-! Unit length and unit diameter give the angular average π/2 in the leading kernel. -/

set_option autoImplicit false

open scoped Interval

namespace Coelestis.SoftMatter

example :
    (∫ x in (0 : ℝ)..Real.pi, (2 * |Real.sin x|) * (Real.sin x / 2)) = Real.pi / 2 := by
  simpa using onsager_isotropic_excluded_volume 1 1

end Coelestis.SoftMatter
