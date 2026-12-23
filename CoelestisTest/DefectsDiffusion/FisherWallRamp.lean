import Coelestis.DefectsDiffusion.FisherWallRamp

set_option autoImplicit false

namespace CoelestisTest.DefectsDiffusion

open Coelestis.DefectsDiffusion

example : (∫ s in (0 : ℝ)..1, (1 - s) ^ (-(1 / 2 : ℝ))) = 2 := by
  simpa using fisher_abel_constant 1 1 (by norm_num)

example : (∫ s in (0 : ℝ)..1, (1 - s) ^ (-(1 / 2 : ℝ))) - 1 = 1 := by
  simpa using fisher_wall_ramp_freezing_error 1 0 1 (by norm_num)

private lemma sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Non-unit ramp: `t = 4`, `m = 3` gives `∫₀⁴ 3 (4 − s)^(−1/2) ds = 2·3·√4 = 12`. -/
example : (∫ s in (0 : ℝ)..4, 3 * (4 - s) ^ (-(1 / 2 : ℝ))) = 12 := by
  rw [fisher_abel_constant 4 3 (by norm_num), sqrt_four]
  norm_num

/-- Freezing error at `t = 4`, `C₀ = 5`, `m = 3`: the difference equals `m √t = 6`. -/
example : (5 / Real.sqrt 4 + (∫ s in (0 : ℝ)..4, 3 * (4 - s) ^ (-(1 / 2 : ℝ)))) -
    (5 + 3 * 4) / Real.sqrt 4 = 6 := by
  rw [fisher_wall_ramp_freezing_error 4 5 3 (by norm_num), sqrt_four]
  norm_num

end CoelestisTest.DefectsDiffusion
