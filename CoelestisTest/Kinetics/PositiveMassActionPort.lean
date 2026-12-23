import Coelestis.Kinetics.PositiveMassActionPort

/-! # Unit parameters realize a positive unit catalytic flux. -/
namespace CoelestisTest.Kinetics

open Coelestis.Kinetics

example : (1 : ℝ) / 1 * (1 * 1) = 1 :=
  (positive_occupancy_local_port (u := 1) (B := 1) (t := 1) (E := 1) (J := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.2.2.1

/-- Non-unit parameters `u = 2`, `B = 3`, `t = 5`, `E = 7`, `J = 11`: rate constants
`a = 6/42 = 1/7`, `k_off = 5/3`, `k_cat = 1/3`, occupancies `S = 66`, `C = 33`. The theorem gives
the balanced binding step `a E S = (k_off + k_cat) C` (both `66`) and the flux `k_cat C = 11`. -/
example : (1 + 5 : ℝ) / (3 * 2 * 7) * 7 * (2 * 11 * 3) - (5 / 3 + 1 / 3) * (11 * 3) = 0 ∧
    (1 : ℝ) / 3 * (11 * 3) = 11 :=
  let h := positive_occupancy_local_port (u := 2) (B := 3) (t := 5) (E := 7) (J := 11)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

end CoelestisTest.Kinetics
