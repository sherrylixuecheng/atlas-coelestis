import Coelestis.Relativistic.DiracAngularOrdering
import Mathlib.Tactic.NormNum

/-! # The n=2 shell has two ordered angular channels at nonzero coupling. -/
namespace CoelestisTest.Relativistic

open Coelestis.Relativistic

example : diracEnergyRatio (1 / 2) 2 1 < diracEnergyRatio (1 / 2) 2 2 :=
  dirac_angular_order (by norm_num) (by norm_num) (by norm_num) le_rfl

example : diracEnergyRatio 0 2 1 = 1 := by
  simp [diracEnergyRatio]

end CoelestisTest.Relativistic
