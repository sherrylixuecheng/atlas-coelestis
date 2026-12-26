import Coelestis.AdvancedQuantum.MultichannelLeakage

/-! Tests for QA-32. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

open Matrix
open scoped Matrix ComplexOrder

private def leakQ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
private def leakR : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
/-- A raising jump and a dephasing jump. -/
private def leakJumps : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 0; 1, 0], !![1, 0; 0, -1]]

private theorem leakQ_sq : leakQ * leakQ = leakQ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [leakQ, Matrix.mul_apply, Fin.sum_univ_two]
private theorem leakQ_herm : leakQᴴ = leakQ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [leakQ]
private theorem leakQ_left : leakQ * (leakR * leakRᴴ) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [leakQ, leakR, Matrix.mul_apply, Fin.sum_univ_two]
private theorem leakQ_right : leakR * leakRᴴ * leakQ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [leakQ, leakR, Matrix.mul_apply, Fin.sum_univ_two]

/-- Non-vacuity and known answer: only the raising jump leaks, with total rate one. -/
example (K : Matrix (Fin 2) (Fin 2) ℂ) :
    trace (leakQ * gklsMultiChannel K leakJumps (leakR * leakRᴴ)) = 1 := by
  rw [complex_gkls_multi_leakage leakQ K leakJumps leakR leakQ_sq leakQ_herm leakQ_left leakQ_right]
  simp [leakQ, leakR, leakJumps, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- The dephasing jump alone gives no leakage. -/
example (K : Matrix (Fin 2) (Fin 2) ℂ) :
    trace (leakQ * gklsMultiChannel K (fun _ : Fin 1 => !![1, 0; 0, -1]) (leakR * leakRᴴ)) = 0 := by
  rw [complex_gkls_multi_zero_leakage_iff leakQ K _ leakR leakQ_sq leakQ_herm leakQ_left leakQ_right]
  intro k
  ext i j
  fin_cases i <;> fin_cases j <;> simp [leakQ, leakR, Matrix.mul_apply, Fin.sum_univ_two]

end Coelestis.AdvancedQuantum
