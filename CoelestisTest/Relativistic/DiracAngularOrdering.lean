import Coelestis.Relativistic.DiracAngularOrdering
import Mathlib.Tactic.NormNum

/-! # The n=2 shell has two ordered angular channels at nonzero coupling. -/
namespace CoelestisTest.Relativistic

open Coelestis.Relativistic

example : diracEnergyRatio (1 / 2) 2 1 < diracEnergyRatio (1 / 2) 2 2 :=
  dirac_angular_order (by norm_num) (by norm_num) (by norm_num) le_rfl

example : diracEnergyRatio 0 2 1 = 1 := by
  simp [diracEnergyRatio]

/-- Known answer at non-zero coupling: the `1s` level with `Zα = 3/5` has
`E/mc² = √(1 - (3/5)²) = 4/5`. -/
example : diracEnergyRatio (3 / 5) 1 1 = 4 / 5 := by
  have h1 : Real.sqrt ((1 : ℝ) ^ 2 - (3 / 5) ^ 2) = 4 / 5 := by
    rw [show (1 : ℝ) ^ 2 - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2 : Real.sqrt (1 + (3 / 5 / (1 - 1 + 4 / 5)) ^ 2) = 5 / 4 := by
    rw [show (1 : ℝ) + (3 / 5 / (1 - 1 + 4 / 5)) ^ 2 = (5 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [diracEnergyRatio, h1, h2]
  norm_num

/-- Ordering in the `n = 3` shell at coupling `Zα = 3/5`: `k = 1 < k = 3`. -/
example : diracEnergyRatio (3 / 5) 3 1 < diracEnergyRatio (3 / 5) 3 3 :=
  dirac_angular_order (by norm_num) (by norm_num) (by norm_num) le_rfl

end CoelestisTest.Relativistic
