import Coelestis.Electrochemistry.RandlesSevcik

/-!
# Tests for EC-17 · Randles–Ševčík scaling

The unit-parameter current at the formal potential is strictly positive. Quadrupling
the scan rate doubles the current at the same dimensionless potential.
-/

namespace Coelestis.Electrochemistry.Test

example : reversibleSweepSlope 0 = 1 / 4 := by
  norm_num [reversibleSweepSlope]

example : 0 < reversibleSweepCurrent 1 1 1 1 1 1 0 0 := by
  rw [reversible_sweep_current_scaling (by norm_num) (by norm_num)]
  simpa using reversible_sweep_response_pos 0

example (t : ℝ) :
    reversibleSweepCurrent 1 1 1 1 1 4 0 (t / 4) =
      2 * reversibleSweepCurrent 1 1 1 1 1 1 0 t := by
  rw [reversible_sweep_current_scaling (by norm_num) (by norm_num),
    reversible_sweep_current_scaling (by norm_num) (by norm_num)]
  have hSqrt : Real.sqrt 4 = 2 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
    norm_num
  simp [hSqrt, mul_div_cancel₀]

end Coelestis.Electrochemistry.Test
