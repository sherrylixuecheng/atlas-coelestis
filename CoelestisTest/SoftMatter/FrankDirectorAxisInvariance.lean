import Coelestis.SoftMatter.FrankDirectorAxisInvariance

/-! Concrete checks for the three-constant frank energy under transverse rotations model. -/

set_option autoImplicit false

namespace Coelestis.SoftMatter

example : ((0 : ℝ) * 3 - 1 * 4) ^ 2 + (1 * 3 + 0 * 4) ^ 2 = 25 := by
  calc
    _ = (3 : ℝ) ^ 2 + 4 ^ 2 :=
      (frank_transverse_distortions_invariant 1 2 3 4 3 4 0 1 (by norm_num)).2.2
    _ = _ := by norm_num

end Coelestis.SoftMatter
