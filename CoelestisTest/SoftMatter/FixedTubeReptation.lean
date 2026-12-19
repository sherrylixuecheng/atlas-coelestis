import Coelestis.SoftMatter.FixedTubeReptation

/-! With unit model constants and four segments, the time is 64 and diffusivity is 1/16. -/

set_option autoImplicit false

namespace Coelestis.SoftMatter

example : fixedTubeTime 1 1 1 1 4 = 64 ∧ fixedTubeSelfDiffusion 1 1 1 1 1 1 4 = 1 / 16 := by
  have h := fixedTube_reptation_powers 1 1 1 1 1 1 4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

end Coelestis.SoftMatter
