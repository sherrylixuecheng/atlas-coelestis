import Coelestis.CriticalPhenomena.TriangleIsingGHS

open Coelestis.CriticalPhenomena

example : triangleIsingCumulantNumerator 1 1 1 2 2 2 = 0 := by
  norm_num [triangleIsingCumulantNumerator]

example : triangleIsingCumulantNumerator 2 2 2 2 2 2 < 0 := by
  norm_num [triangleIsingCumulantNumerator]
