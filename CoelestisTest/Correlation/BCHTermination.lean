import Coelestis.Correlation.BCHTermination
import Mathlib.Tactic.FinCases

/-!
# Tests for CR-09 · Exact termination of the BCH conjugation expansion

For `H = [[0, 1], [1, 0]]` and the square-zero matrix `T = [[0, 1], [0, 0]]`,
the first commutator is `diag(-1, 1)`. The second commutator is nonzero and
the third vanishes. The quadratic sum at this cutoff has entries
`[[-1, 0], [1, 1]]`.
-/

namespace Coelestis.Correlation.BCHTerminationTest

open Matrix FQChem.VariationalMethods

private abbrev H : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
private abbrev T : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

example : T ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [sq, Matrix.mul_apply, Fin.sum_univ_two]

private theorem first : bchCommutatorIterate H T 1 = !![-1, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bchCommutatorIterate, Matrix.mul_apply, Fin.sum_univ_two]

private theorem second : bchCommutatorIterate H T 2 = !![0, -2; 0, 0] := by
  change bchCommutatorIterate H T 1 * T - T * bchCommutatorIterate H T 1 = _
  rw [first]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

private theorem third : bchCommutatorIterate H T 3 = 0 := by
  change bchCommutatorIterate H T 2 * T - T * bchCommutatorIterate H T 2 = _
  rw [second]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

example : bchCommutatorIterate H T 2 ≠ 0 ∧ bchCommutatorIterate H T 3 = 0 := by
  refine ⟨?_, third⟩
  rw [second]
  intro h
  have hEntry := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1) h
  norm_num at hEntry

example : transformed H T = !![-1, 0; 1, 1] := by
  rw [bch_termination H T 2 third]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, first, second]
  change ((Nat.factorial 0 : ℝ)⁻¹) • H + _ + _ = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Nat.factorial, Complex.real_smul]

end Coelestis.Correlation.BCHTerminationTest
