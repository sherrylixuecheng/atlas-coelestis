import Coelestis.CriticalPhenomena.BerlinKacMeshNearZero

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

example : berlinKacWedgeSum 1 1 (fun _ _ _ => 1) = 1 := by
  norm_num [berlinKacWedgeSum, show Finset.Icc 1 1 = {1} by simp]

example : berlinKacWedgeSum 0 1 (fun _ _ _ => 0) = 0 := by
  simp [berlinKacWedgeSum]

end Coelestis.CriticalPhenomena

namespace BKTest
open Coelestis.CriticalPhenomena

-- N = 2, q = 1/2, gap n j k = n²: wedge sum (1/8)(1 + 4·(1/4)) = 1/4 (hand-computed).
example : berlinKacWedgeSum 2 (1 / 2) (fun n _ _ => (n : ℝ) ^ 2) = 1 / 4 := by
  rw [berlinKacWedgeSum, show Finset.Icc 1 2 = {1, 2} by decide]
  simp
  norm_num

example : berlinKacWedgeSum 2 (1 / 2) (fun n _ _ => (n : ℝ) ^ 2) ≤ 1 / 2 * 2 / 1 :=
  berlinKac_wedge_near_zero 2 (1 / 2) 1 (by norm_num) (by norm_num) _ (by
    intro n _ j _ k _
    nlinarith [sq_nonneg (n : ℝ)])

end BKTest
