import Coelestis.DefectsDiffusion.FisherWallRamp

set_option autoImplicit false

namespace CoelestisTest.DefectsDiffusion

open Coelestis.DefectsDiffusion

example : (∫ s in (0 : ℝ)..1, (1 - s) ^ (-(1 / 2 : ℝ))) = 2 := by
  simpa using fisher_abel_constant 1 1 (by norm_num)

example : (∫ s in (0 : ℝ)..1, (1 - s) ^ (-(1 / 2 : ℝ))) - 1 = 1 := by
  simpa using fisher_wall_ramp_freezing_error 1 0 1 (by norm_num)

end CoelestisTest.DefectsDiffusion
