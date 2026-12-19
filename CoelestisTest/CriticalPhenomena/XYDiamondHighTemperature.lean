import Coelestis.CriticalPhenomena.XYDiamondHighTemperature

open Coelestis.CriticalPhenomena Coelestis.CriticalPhenomena.XYFourier

example : (1/8:ℝ) ∈ planarXYSubunit :=
  diamond_high_temperature_interval (by constructor <;> norm_num)

example : planarXYDiamondSum 16 8 (1/8) < 1 := by
  calc
    planarXYDiamondSum 16 8 (1/8) ≤ 8 * (8 : ℝ) * (4 * (1/8 : ℝ)) ^ 8 :=
      diamond_high_temperature_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    _ < 1 := by norm_num
