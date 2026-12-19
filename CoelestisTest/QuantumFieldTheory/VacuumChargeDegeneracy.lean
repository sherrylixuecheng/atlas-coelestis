import Coelestis.QuantumFieldTheory.VacuumChargeDegeneracy

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.QuantumFieldTheory

example :
    ∃ j : Fin 2, j ≠ 0 ∧ (fun _ : Fin 2 => (0 : ℝ)) j = 0 := by
  refine goldstone_finite_charge_degeneracy (fun _ => 0)
    (fun i j => if i = 0 ∧ j = 1 then 1 else 0)
    (fun i j => if i = 1 ∧ j = 0 then 1 else 0) 0 (by simp) ?_
  norm_num [Fin.sum_univ_two]

end Coelestis.QuantumFieldTheory
