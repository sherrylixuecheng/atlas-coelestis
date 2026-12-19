import Coelestis.CondensedMatter.GLInterfaceInfimum

open Coelestis.CondensedMatter

example : 0 < sInf (glInterfaceEnergies (1/2)) := by
  refine (gl_subcritical_infimum_pos (κ := 1/2) (by norm_num) ?_).2
  rw [lt_div_iff₀ (by positivity : 0 < Real.sqrt 2)]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

example : sInf (glInterfaceEnergies (1 / Real.sqrt 2)) = 0 := gl_critical_infimum
