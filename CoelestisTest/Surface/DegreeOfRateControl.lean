import Coelestis.Surface.DegreeOfRateControl

/-!
# Tests for the degree of rate control

1. **Known answer**: a two-step serial cycle with `k = (1, 1)` has turnover `1/2`; with
   `k = (1, 3)` the turnover is `3/4` and the degrees of rate control are `3/4` and `1/4`.
2. **Non-vacuity of the sum rule**: the serial turnover at `k = (1, 3)` satisfies every
   hypothesis of `degreeOfRateControl_sum` (differentiable, nonzero, homogeneous).
3. **Rate-determining step**: the slow step `k₁ = 1` carries the larger degree of rate control.
-/

namespace Coelestis.Surface.DegreeOfRateControlTest

open Coelestis.Surface

/-- Test 1. -/
example : serialTurnover ![(1 : ℝ), 1] = 1 / 2 ∧ serialTurnover ![(1 : ℝ), 3] = 3 / 4 ∧
    degreeOfRateControl serialTurnover ![(1 : ℝ), 3] 0 = 3 / 4 ∧
    degreeOfRateControl serialTurnover ![(1 : ℝ), 3] 1 = 1 / 4 := by
  have hk : ∀ i, 0 < (![(1 : ℝ), 3] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  have h13 : serialTurnover ![(1 : ℝ), 3] = 3 / 4 := by
    simp [serialTurnover, Fin.sum_univ_two]; norm_num
  refine ⟨by simp [serialTurnover, Fin.sum_univ_two]; norm_num, h13, ?_, ?_⟩
  · rw [serial_degreeOfRateControl hk 0, h13]; norm_num
  · rw [serial_degreeOfRateControl hk 1, h13]; norm_num

/-- Test 2. -/
example : ∑ i, degreeOfRateControl serialTurnover ![(1 : ℝ), 3] i = 1 := by
  have hk : ∀ i, 0 < (![(1 : ℝ), 3] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  refine degreeOfRateControl_sum serialTurnover _ (serialTurnover_differentiableAt hk) ?_
    (fun t ht => serialTurnover_smul _ ht)
  simp [serialTurnover, Fin.sum_univ_two]; norm_num

/-- Test 3. -/
example : degreeOfRateControl serialTurnover ![(1 : ℝ), 3] 1 <
    degreeOfRateControl serialTurnover ![(1 : ℝ), 3] 0 := by
  have hk : ∀ i, 0 < (![(1 : ℝ), 3] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  rw [serial_degreeOfRateControl hk 0, serial_degreeOfRateControl hk 1]
  have : 0 < serialTurnover ![(1 : ℝ), 3] := by
    simp [serialTurnover, Fin.sum_univ_two]; norm_num
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  linarith [div_lt_div_of_pos_left this (by norm_num : (0:ℝ) < 1) (by norm_num : (1:ℝ) < 3),
    div_one (serialTurnover ![(1 : ℝ), 3])]

end Coelestis.Surface.DegreeOfRateControlTest
