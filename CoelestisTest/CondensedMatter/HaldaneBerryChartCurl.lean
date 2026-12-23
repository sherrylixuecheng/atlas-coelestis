import Coelestis.CondensedMatter.HaldaneBerryChartCurl

/-! # CD-14 · Unit north-pole chart and orientation -/

open Coelestis.CondensedMatter

example : haldaneOccupiedCurvature 0 0 1 1 0 0 0 1 0 = 1 / 2 := by
  rw [haldane_berry_chart_curl 0 0 1 1 0 0 0 1 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  norm_num

open Coelestis.CondensedMatter Filter Matrix
open scoped Topology

-- Generic point n = (2/3, 1/3, 2/3), tangents a = (1, 0, -1) and b = n × a = (-1/3, 4/3, -1/3):
-- the chart formula gives 4/5 + 1/5 = 1 = n·(a × b)/2 (hand-computed).
example : haldaneOccupiedCurvature (2 / 3) (1 / 3) (2 / 3) 1 0 (-1) (-1 / 3) (4 / 3) (-1 / 3)
    = 1 := by
  rw [haldane_berry_chart_curl (2 / 3) (1 / 3) (2 / 3) 1 0 (-1) (-1 / 3) (4 / 3) (-1 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
