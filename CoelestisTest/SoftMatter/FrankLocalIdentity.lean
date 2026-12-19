import Coelestis.SoftMatter.FrankLocalIdentity

/-! A local gradient with nonzero transverse determinant gives a nonzero correction. -/

set_option autoImplicit false

namespace Coelestis.SoftMatter

example : (2 / 2 : ℝ) * ((1 + 4) ^ 2 + (3 - 2) ^ 2 + (5 ^ 2 + 6 ^ 2)) = 87 := by
  calc
    _ = (2 / 2 : ℝ) * (1 ^ 2 + 2 ^ 2 + 3 ^ 2 + 4 ^ 2 + 5 ^ 2 + 6 ^ 2) +
        2 * (1 * 4 - 2 * 3) := frank_oneConstant_local_identity 2 1 2 3 4 5 6
    _ = _ := by norm_num

end Coelestis.SoftMatter
