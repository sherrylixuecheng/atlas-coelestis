import Coelestis.SoftMatter.EinsteinStressletViscosity

/-! Concrete checks for the stresslet reduction of einstein viscosity model. -/

set_option autoImplicit false

namespace Coelestis.SoftMatter

example : HasDerivAt
    (fun fraction : ℝ =>
      (2 * 2 * 1 + (fraction / (4 * Real.pi * 1 ^ 3 / 3)) *
        (20 * Real.pi * 1 ^ 3 * 2 / 3 * 1)) / (2 * 1)) 5 0 := by
  convert einstein_stresslet_viscosity 1 2 1 (by norm_num) (by norm_num) using 1
  norm_num

end Coelestis.SoftMatter
