import Coelestis.CriticalPhenomena.MerminWagnerLine

open Coelestis.CriticalPhenomena

example : (1 / 2 : ℝ) ≤ merminWagnerLineIntegral 1 1 := by
  simpa using merminWagner_line_integral_lower 1 1 (by norm_num) (by norm_num)
