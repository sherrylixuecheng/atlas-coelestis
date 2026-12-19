import Coelestis.Thermodynamics.CoolingMasterBudget

open Coelestis.Thermodynamics

-- One decaying excited level saturates the instantaneous loss bound.
example : 0 ≤ 3 * (∑ _ : Unit, (2/3 : ℝ)) +
    ∑ i : Unit, ∑ y : Bool × Unit,
      ((if y.1 then (2/3 : ℝ) else 1/3) * 0 - 2/3 * (if y.1 then 0 else 3)) := by
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool]

example (i : Fin 4) : (∑ _ : Fin 4, (2 : ℝ)) ≤ Fintype.card (Fin 4) * (2 : ℝ) :=
  cooling_channel_budget (fun _ _ : Fin 4 => 2) 2 (fun _ _ => le_rfl) i
