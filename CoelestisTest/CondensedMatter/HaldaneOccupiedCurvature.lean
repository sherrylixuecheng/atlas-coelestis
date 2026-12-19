import Coelestis.CondensedMatter.HaldaneOccupiedCurvature

/-! # CD-14 · North and south pole curvature with positively oriented tangent vectors -/

set_option autoImplicit false
open Coelestis.CondensedMatter

example : haldaneOccupiedCurvature 0 0 1 1 0 0 0 1 0 = 1 / 2 := by
  rw [haldane_occupied_curvature_formula]
  norm_num

example : haldaneOccupiedCurvature 0 0 (-1) 1 0 0 0 1 0 = -(1 / 2) := by
  rw [haldane_occupied_curvature_formula]
  norm_num
