import Coelestis.ChemicalEngineering.Leveque

/-! # Tests for the Lévêque similarity solution -/

namespace Coelestis.ChemicalEngineering.LevequeTest

open Filter
open scoped Topology

/-- At positive downstream distance the temperature and wall slope coexist,
with a strictly positive normalizing integral. -/
example : levequeTemperature 1 0 = 0 ∧
    deriv (levequeTemperature 1) 0 = 1 / levequeNorm ∧ 0 < levequeNorm := by
  have h := leveque_solution (x := 1) one_pos
  exact ⟨h.1, by simpa using h.2.2.2.1, h.2.2.2.2⟩

/-- At a positive distance from the wall the inlet limit is attained. -/
example : Tendsto (fun x => levequeTemperature x 1) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
  leveque_inlet one_pos

end Coelestis.ChemicalEngineering.LevequeTest

open Coelestis.ChemicalEngineering Filter
open scoped Topology

-- Downstream distance x = 8: 8^(-1/3) = 1/2, so the wall slope is (1/2)/levequeNorm.
example : levequeTemperature 8 0 = 0 ∧
    deriv (levequeTemperature 8) 0 = (1 / 2) / levequeNorm := by
  have h := leveque_solution (x := 8) (by norm_num)
  have h8 : (8 : ℝ) ^ (-(1 / 3) : ℝ) = 1 / 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact ⟨h.1, by rw [h.2.2.2.1, h8]⟩

example : Tendsto (fun x => levequeTemperature x 3) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
  leveque_inlet (by norm_num)
