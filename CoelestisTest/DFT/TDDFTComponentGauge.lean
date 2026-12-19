import Coelestis.DFT.TDDFTComponentGauge
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Two uncoupled sites retain a zero-sum gauge direction in every state. -/
namespace CoelestisTest.DFT

open Coelestis.DFT DFT.Lattice.TDDFT Matrix

private def H : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1,2]
private def n (j c : Fin 2) : ℝ := if j = c then 1 else 0
private def w : Fin 2 → ℝ := ![1,-1]

example (ψ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ¬ IsUnit (kJ H n ψ) := by
  apply td_component_gauge_not_unit H n ψ w
  · intro h
    have hz := congrFun h 0
    norm_num [w] at hz
  · norm_num [w, Fin.sum_univ_two]
  · have h : (∑ j, w j • Nmat n j) = diagonal w := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Nmat, n, w, diagonal_apply, Fin.sum_univ_two]
    rw [h]
    show H * diagonal w = diagonal w * H
    simp [H, diagonal_mul_diagonal, mul_comm]

end CoelestisTest.DFT
