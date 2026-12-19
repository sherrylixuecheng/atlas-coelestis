import Coelestis.CriticalPhenomena.PlanarXYZeroCoupling

open Coelestis.CriticalPhenomena

example : planarXYCorrelation 1 0 (0, 0) (1, 0) = 0 := by
  apply planarXY_zero_off_diagonal
  · norm_num [planarXYBox]
  · norm_num [planarXYBox]
  · decide
