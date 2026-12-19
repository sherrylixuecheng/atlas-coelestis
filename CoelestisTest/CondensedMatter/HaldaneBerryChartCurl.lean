import Coelestis.CondensedMatter.HaldaneBerryChartCurl

/-! # CD-14 · Unit north-pole chart and orientation -/

open Coelestis.CondensedMatter

example : haldaneOccupiedCurvature 0 0 1 1 0 0 0 1 0 = 1 / 2 := by
  rw [haldane_berry_chart_curl 0 0 1 1 0 0 0 1 0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  norm_num
