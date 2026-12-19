import Coelestis.CriticalPhenomena.ThreeSpinGHS

namespace Coelestis.CriticalPhenomena.Test

/-- Perfectly aligned endpoints give a strictly negative third centered moment at p = 3/4. -/
example :
    let p : ℝ := 3 / 4
    let m := p * 1 + (1 - p) * (-1)
    p * (1 - m)^3 + (1 - p) * (-1 - m)^3 = -(3 / 4) := by
  norm_num

example :
    let aMean : ℝ := (3 / 4) * 1 + (1 - 3 / 4) * (-1)
    let sMean : ℝ := 2 * (3 / 4) - 1
    (3 / 4 : ℝ) * (1 - aMean) * (1 - sMean) * (1 - aMean) +
      (1 - 3 / 4) * (-1 - aMean) * (-1 - sMean) * (-1 - aMean) ≤ 0 :=
  threeSpinGHS (3 / 4) 1 (-1) 1 (-1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end Coelestis.CriticalPhenomena.Test
