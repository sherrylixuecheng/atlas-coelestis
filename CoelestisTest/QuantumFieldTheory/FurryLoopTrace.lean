import Coelestis.QuantumFieldTheory.FurryLoopTrace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Nonzero oriented traces and a witness for the charge-conjugation hypotheses. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open scoped Matrix

private def swap : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
private def vertex : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
private def propagator : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
private def reversedPropagator : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
private def loop := [(vertex, propagator, reversedPropagator)]

private theorem swap_sq : swap * swap = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [swap, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

example : forwardLoopTrace loop + reverseLoopTrace loop = 0 := by
  refine oddLoopTrace_pair_cancels loop swap swap swap_sq swap_sq ?_ ?_ ?_
  · intro block hBlock
    simp [loop] at hBlock
    subst block
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num [swap, vertex]
  · intro block hBlock
    simp [loop] at hBlock
    subst block
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num [swap, propagator, reversedPropagator]
  · show Odd 1
    exact ⟨0, rfl⟩

example : forwardLoopTrace loop = 1 := by
  norm_num [forwardLoopTrace, loop, vertex, propagator, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_two]

example : reverseLoopTrace loop = -1 := by
  norm_num [reverseLoopTrace, loop, vertex, reversedPropagator, Matrix.trace,
    Matrix.mul_apply, Fin.sum_univ_two]

end Coelestis.QuantumFieldTheory
