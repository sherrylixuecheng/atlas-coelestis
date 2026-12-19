import Coelestis.CriticalPhenomena.MerminWagnerSquareFixedField

open Coelestis.CriticalPhenomena Filter Topology

example : -Real.log (3*(1/4)) ≤
    6 * (1/4)^2 * merminWagnerSquareModes 4 (1/4) (1/4) := by
  apply mw_square_fixed_field <;> norm_num

example : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply mw_square_zero_field _ 1
  exact Eventually.of_forall fun _ => by norm_num
