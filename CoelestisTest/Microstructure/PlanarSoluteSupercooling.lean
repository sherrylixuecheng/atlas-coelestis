import Coelestis.Microstructure.PlanarSoluteSupercooling

namespace Coelestis.Microstructure.Test

example : planarLiquidusRise 1 1 1 1 (1/2) 0 = 0 := by
  simp [planarLiquidusRise]

example : 0 < deriv (fun x => planarLiquidusRise 1 1 1 1 (1/2) x - (1/2) * x) 0 :=
  (planar_supercooling_threshold 1 1 1 1 (1/2) (1/2) (by norm_num) (by norm_num)
    (by norm_num)).mpr (by norm_num)

/-- Non-unit data `V = 2`, `D = 3`, `m = 5`, `C₀ = 1`, `k = 1/4`: the liquidus amplitude is
`m C₀ (1 − k)/k = 15` and the critical gradient is `V · m C₀ (1 − k)/(k D) = 2 · 5 = 10`.
A gradient `G = 9` is below it (constitutional supercooling). -/
example : 0 < deriv (fun x => planarLiquidusRise 2 3 5 1 (1 / 4) x - 9 * x) 0 :=
  (planar_supercooling_threshold 2 3 5 1 (1 / 4) 9 (by norm_num) (by norm_num)
    (by norm_num)).mpr (by norm_num)

/-- `G = 11` exceeds the critical gradient `10`: no supercooling at the interface. -/
example : ¬ 0 < deriv (fun x => planarLiquidusRise 2 3 5 1 (1 / 4) x - 11 * x) 0 := by
  rw [planar_supercooling_threshold 2 3 5 1 (1 / 4) 11 (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Known answer: at `x = (D/V) log 2 = (3/2) log 2` the rise is half its amplitude, `15/2`. -/
example : planarLiquidusRise 2 3 5 1 (1 / 4) (3 / 2 * Real.log 2) = 15 / 2 := by
  unfold planarLiquidusRise
  rw [show -((2 : ℝ) / 3) * (3 / 2 * Real.log 2) = -Real.log 2 by ring, Real.exp_neg,
    Real.exp_log (by norm_num)]
  norm_num

end Coelestis.Microstructure.Test
