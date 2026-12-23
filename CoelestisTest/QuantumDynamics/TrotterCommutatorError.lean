import Coelestis.QuantumDynamics.TrotterCommutatorError
import Mathlib.Analysis.Matrix.Normed

open Coelestis.QuantumDynamics

open NormedSpace

example : HasDerivAt (deriv (trotterDefect (1 : ℝ) 2)) 0 0 := by
  simpa using trotter_defect_second_derivative (1 : ℝ) 2

example : trotterDefect (1 : ℝ) 2 0 = 0 := by simp [trotterDefect]

namespace CoelestisTest.QuantumDynamics.TrotterCommutator

open scoped Matrix.Norms.Operator

/-! Noncommuting generators: real `2 × 2` matrices with the `L∞` operator norm, `A = E₁₂`,
`B = E₂₁`, whose commutator `[A, B] = diag(1, −1)` is nonzero. -/

/-- `E₁₂`. -/
private def A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
/-- `E₂₁`. -/
private def B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

private lemma commutator_AB : A * B - B * A = !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply]

/-- The second derivative of the one-step defect is the nonzero commutator `diag(1, −1)`. -/
example : HasDerivAt (deriv (trotterDefect A B)) !![1, 0; 0, -1] 0 := by
  have h := trotter_defect_second_derivative A B
  rw [commutator_AB] at h
  exact h

/-- The contractive error theorem applies to the noncommuting pair; its hypotheses hold
together (here at `t = 0`, `n = 1`, where both steps are the identity). -/
example : ‖(NormedSpace.exp ((0 / (1 : ℕ) : ℝ) • A) *
      NormedSpace.exp ((0 / (1 : ℕ) : ℝ) • B)) ^ 1 - NormedSpace.exp ((0 : ℝ) • (A + B))‖ ≤
      (‖A * B - B * A‖ + 1) * 0 ^ 2 / (1 : ℕ) := by
  obtain ⟨δ, hδ, hErr⟩ := trotter_contractive_error A B one_pos
  exact hErr 0 1 le_rfl one_pos (by simpa using hδ) (by simp) (by simp)

end CoelestisTest.QuantumDynamics.TrotterCommutator
