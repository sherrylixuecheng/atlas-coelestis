import Coelestis.CriticalPhenomena.TriangleIsingGHS

open Coelestis.CriticalPhenomena

example : triangleIsingCumulantNumerator 1 1 1 2 2 2 = 0 := by
  norm_num [triangleIsingCumulantNumerator]

example : triangleIsingCumulantNumerator 2 2 2 2 2 2 < 0 := by
  norm_num [triangleIsingCumulantNumerator]

/-- GHS sign at distinct, non-unit bond and field weights `a, b, c = 2, 3, 5`,
`u, v, w = 2, 3, 4` (all `≥ 1`). -/
example : triangleIsingCumulantNumerator 2 3 5 2 3 4 ≤ 0 :=
  triangle_ising_ghs_distinct 2 3 5 2 3 4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
