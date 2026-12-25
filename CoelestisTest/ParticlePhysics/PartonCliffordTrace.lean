import Coelestis.ParticlePhysics.PartonCliffordTrace

/-! # PP-22 · Four-factor trace with Dirac gamma matrices

Witness (W): the Dirac-representation matrices `γ⁰ = diag(1, 1, -1, -1)` and
`γ¹ = [[0, σ₁], [-σ₁, 0]]`, whose anticommutators encode the Minkowski metric
`g⁰⁰ = 1`, `g¹¹ = -1`, `g⁰¹ = 0`. The trace theorem is applied in the orders
`γ⁰ γ⁰ γ¹ γ¹` and `γ⁰ γ¹ γ⁰ γ¹`.

Known answers (K): `tr(γ⁰γ⁰γ¹γ¹) = 4 g⁰⁰ g¹¹ = -4` and `tr(γ⁰γ¹γ⁰γ¹) = -4 g⁰⁰ g¹¹ = 4`;
the first is also checked by direct matrix multiplication, independently of the theorem.
-/

open Coelestis.ParticlePhysics

private def gamma0 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

private def gamma1 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]

private theorem anti00 : gamma0 * gamma0 + gamma0 * gamma0 = (2 * (1 : ℂ)) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gamma0, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;> norm_num

private theorem anti11 : gamma1 * gamma1 + gamma1 * gamma1 = (2 * (-1 : ℂ)) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gamma1, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;> norm_num

private theorem anti01 : gamma0 * gamma1 + gamma1 * gamma0 = (2 * (0 : ℂ)) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gamma0, gamma1, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

private theorem anti10 : gamma1 * gamma0 + gamma0 * gamma1 = (2 * (0 : ℂ)) • 1 := by
  rw [add_comm]; exact anti01

-- Known answer by direct multiplication: `tr(γ⁰γ⁰γ¹γ¹) = -4`.
example : Matrix.trace (gamma0 * gamma0 * gamma1 * gamma1) = -4 := by
  simp [Matrix.trace, Fin.sum_univ_four, gamma0, gamma1, Matrix.mul_apply]
  norm_num

-- Witness and known answer: the trace theorem gives `4 g⁰⁰ g¹¹ = -4`.
example : Matrix.trace (gamma0 * gamma0 * gamma1 * gamma1) = -4 := by
  rw [parton_clifford_trace_four gamma0 gamma0 gamma1 gamma1 1 0 0 0 0 (-1)
    anti00 anti01 anti01 anti01 anti01 anti11]
  norm_num

-- Witness and known answer: reordering flips the sign, `-4 g⁰⁰ g¹¹ = 4`.
example : Matrix.trace (gamma0 * gamma1 * gamma0 * gamma1) = 4 := by
  rw [parton_clifford_trace_four gamma0 gamma1 gamma0 gamma1 0 1 0 0 (-1) 0
    anti01 anti00 anti01 anti10 anti11 anti01]
  norm_num
