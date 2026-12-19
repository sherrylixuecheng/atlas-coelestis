import Coelestis.CriticalPhenomena.SimonLiebDiamondCut

open Coelestis.CriticalPhenomena

example : simonLiebDiamondCorrelation (1 / 2) (1 / 2) (1 / 2) (1 / 2) = 8 / 17 := by
  rw [simon_lieb_diamond_formula]
  norm_num
