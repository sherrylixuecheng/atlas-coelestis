import Coelestis.CondensedMatter.LiebMattisUnequalTrimer

open Coelestis.CondensedMatter

example : unequalTrimerLaplaceTop 3 8 = 18 := by
  unfold unequalTrimerLaplaceTop
  have hs : Real.sqrt 49 = 7 := by
    rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [hs]
