import Coelestis.QuantumFieldTheory.GellMannLowAdiabaticEstimate

/-! QF-31 · Transport at a rank-one projection with a nonzero symmetric tangent. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

private def P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
private def tangent : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

example : P * P = P := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [P, Matrix.mul_apply, Fin.sum_univ_two]

example : tangent * P - P * tangent = !![0, -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [P, tangent, Matrix.mul_apply, Fin.sum_univ_two]

example : (tangent * P - P * tangent) * P -
    P * (tangent * P - P * tangent) = tangent := by
  apply gellMannLow_projection_transport
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P, tangent, Matrix.mul_apply, Fin.sum_univ_two]

example :
    let H := (2 : ℝ) • P + (5 : ℝ) • (1 - P)
    let X := ((5 : ℝ) - 2)⁻¹ • tangent
    H * X - X * H = tangent * P - P * tangent :=
  gellMannLow_twoBand_primitive P tangent 2 5 (by norm_num)

end Coelestis.QuantumFieldTheory
