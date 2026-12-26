import Coelestis.QuantumFoundations.QubitTraceRuleFailure

/-! Draft author: Claude Opus 5.6. Unbuilt. -/

/-! # QM-01: the cubic weight on the two axis projections and on their sum. -/

set_option autoImplicit false

namespace CoelestisTest.QuantumFoundations

open Coelestis.QuantumFoundations Matrix

private def up : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
private def down : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]

private theorem up_idem : up * up = up := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [up, Matrix.mul_apply, Fin.sum_univ_two]

private theorem down_idem : down * down = down := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [down, Matrix.mul_apply, Fin.sum_univ_two]

private theorem up_down : up * down = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [up, down, Matrix.mul_apply, Fin.sum_univ_two]

private theorem down_up : down * up = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [up, down, Matrix.mul_apply, Fin.sum_univ_two]

example : cubicWeight (up + down) = cubicWeight up + cubicWeight down :=
  cubicWeight_add up_idem down_idem up_down down_up

example : cubicWeight up = 1 ∧ cubicWeight down = 0 := by
  constructor <;> norm_num [cubicWeight, up, down]

/-- A tilted projection with Bloch component `n_z = 3/5` has weight `76/125`, not `4/5`. -/
example : cubicWeight !![4 / 5, 2 / 5; 2 / 5, 1 / 5] = 76 / 125 := by
  norm_num [cubicWeight]

end CoelestisTest.QuantumFoundations
