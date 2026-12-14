import Coelestis.ParticlePhysics.GellMannOkubo
import Mathlib.Tactic.NormNum

/-! # PP-04 tests

With `a = 100`, `b = -8`, and `c = 2`, all four mass hypotheses in each theorem are
satisfied by the displayed model masses. The octet relation has both sides equal to
`404` and the decuplet spacing is `5`.
-/

namespace Coelestis.ParticlePhysics.Test

example : (2 : ℝ) * (93 + 109) = 3 * 100 + 104 := by
  apply gellMannOkubo_octet 100 (-8) 2 <;> norm_num [gellMannOkuboMass]

example :
    (104 : ℝ) - 99 = 5 ∧ (109 : ℝ) - 104 = 5 ∧ (114 : ℝ) - 109 = 5 := by
  have hMass := gellMannOkubo_decuplet 100 (-8) 2 99 104 109 114
    (by norm_num [gellMannOkuboMass]) (by norm_num [gellMannOkuboMass])
    (by norm_num [gellMannOkuboMass]) (by norm_num [gellMannOkuboMass])
  convert hMass using 2 <;> norm_num

end Coelestis.ParticlePhysics.Test
