import Coelestis.MaterialsResponse.ShockleyReadHall
import Mathlib.Tactic.NormNum

/-!
# Tests for MR-24 · Shockley–Read–Hall recombination through a single trap level

1. **The hypotheses can hold together**: `c_n = c_p = N_t = 1`, `n₁ = p₁ = n_i = 1`, `n = 4`,
   `p = 1` satisfy every hypothesis of `srh_recombination_rate`, and the theorem applies.
2. **Known answer**: for these values the steady-state occupancy is `f = 5/7` and
   `U = (4 − 1)/(1·5 + 1·2) = 3/7`; the net electron capture computed directly from the rate
   definitions at `f = 5/7` is also `3/7`.
3. **Detailed balance witness**: `c_n = c_p = e_n = e_p = N_t = 1`, `n₀ = p₀ = n_i = 1`,
   `f₀ = 1/2` satisfy the balance hypotheses, giving `n₁ p₁ = 1`.
4. **Sign**: with `n = 4`, `p = 1`, `n_i = 1` there is net recombination (`U > 0`); in
   equilibrium (`n = p = n_i = 1`) `U = 0`.
-/

namespace Coelestis.MaterialsResponse.Test

open Coelestis.MaterialsResponse

/-- Test 1: the hypotheses of the main theorem hold together. -/
example :
    netElectronCapture 1 (1 * 1) 1 4 (trapOccupancy 1 1 4 1 1 1) =
        srhRate 4 1 1 1 1 (1 / (1 * 1)) (1 / (1 * 1)) ∧
      netHoleCapture 1 (1 * 1) 1 1 (trapOccupancy 1 1 4 1 1 1) =
        srhRate 4 1 1 1 1 (1 / (1 * 1)) (1 / (1 * 1)) :=
  srh_recombination_rate one_pos one_pos one_pos (by norm_num) zero_le_one one_pos one_pos
    (by norm_num)

/-- Test 2: the steady-state occupancy is `5/7`. -/
example : trapOccupancy 1 1 4 1 1 1 = 5 / 7 := by
  norm_num [trapOccupancy]

/-- Test 2: the SRH rate is `3/7`. -/
example : srhRate 4 1 1 1 1 1 1 = 3 / 7 := by
  norm_num [srhRate]

/-- Test 2: directly from the four rates, the net electron capture at `f = 5/7` is `3/7`, and so
is the net hole capture. -/
example : netElectronCapture 1 1 1 4 (5 / 7) = 3 / 7 ∧ netHoleCapture 1 1 1 1 (5 / 7) = 3 / 7 := by
  norm_num [netElectronCapture, netHoleCapture, electronCapture, electronEmission, holeCapture,
    holeEmission]

/-- Test 3: detailed balance at `f₀ = 1/2` with all coefficients and densities equal to 1. -/
example : (1 : ℝ) / 1 * (1 / 1) = 1 ^ 2 :=
  emission_detailedBalance (cn := 1) (cp := 1) (en := 1) (ep := 1) (Nt := 1) (n0 := 1) (p0 := 1)
    (f0 := 1 / 2) (ni := 1) one_pos one_pos one_pos (by norm_num) (by norm_num)
    (by norm_num [electronCapture, electronEmission])
    (by norm_num [holeCapture, holeEmission]) (by norm_num)

/-- Test 4: excess carriers give net recombination. -/
example : 0 < srhRate 4 1 1 1 1 1 1 :=
  (srhRate_pos_iff one_pos one_pos (by norm_num) zero_le_one one_pos one_pos 1).mpr
    (by norm_num)

/-- Test 4: in equilibrium the rate vanishes. -/
example : srhRate 1 1 1 1 1 1 1 = 0 :=
  (srhRate_eq_zero_iff one_pos one_pos zero_le_one zero_le_one one_pos one_pos 1).mpr
    (by norm_num)

/-- The occupancy of test 2 is a proper fraction. -/
example : 0 < trapOccupancy 1 1 4 1 1 1 ∧ trapOccupancy 1 1 4 1 1 1 < 1 :=
  trapOccupancy_mem_Ioo one_pos one_pos (by norm_num) zero_le_one one_pos one_pos

end Coelestis.MaterialsResponse.Test
