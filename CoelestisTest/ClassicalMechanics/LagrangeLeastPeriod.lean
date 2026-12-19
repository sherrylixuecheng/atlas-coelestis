import Coelestis.ClassicalMechanics.LagrangeLeastPeriod

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open LagrangeThreeBody

private def equalSystem : Parameters := ⟨1, fun _ => 1, 1, one_pos, fun _ => one_pos, one_pos⟩

example : 0 < orbitPeriod equalSystem :=
  (lagrange_labelled_period_isLeast equalSystem).1.1

example : orbitPeriod equalSystem = 2 * Real.pi / Real.sqrt 3 := by
  change 2 * Real.pi / Real.sqrt (1 * totalMass (fun _ => 1) / 1 ^ 3) = _
  norm_num [totalMass, Fin.sum_univ_three]

end Coelestis.ClassicalMechanics
