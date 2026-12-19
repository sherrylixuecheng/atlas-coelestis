import Coelestis.AdvancedQuantum.ComplexGKLSLeakage

open Coelestis.AdvancedQuantum

open Matrix
open scoped Matrix ComplexOrder

example : 0 ≤ (trace ((0 : Matrix Unit Unit ℂ) *
    gklsSingleChannel 1 1 ((1 : Matrix Unit Unit ℂ) * (1 : Matrix Unit Unit ℂ)ᴴ))).re :=
  (complex_gkls_single_leakage 0 1 1 (1 : Matrix Unit Unit ℂ) (by simp) (by simp)
    (by simp) (by simp)).2

-- A jump from |0⟩ to the orthogonal |1⟩ support has unit leakage.
private def targetSupport : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
private def sourceFactor : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
private def unitJump : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

example : trace (targetSupport * gklsSingleChannel 0 unitJump
    (sourceFactor * sourceFactorᴴ)) = 1 := by
  have hQ : targetSupport * targetSupport = targetSupport := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [targetSupport, Matrix.mul_apply, Fin.sum_univ_two]
  have hHerm : targetSupportᴴ = targetSupport := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [targetSupport, Matrix.conjTranspose_apply]
  have hLeft : targetSupport * (sourceFactor * sourceFactorᴴ) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [targetSupport, sourceFactor, Matrix.mul_apply, Matrix.vecMul_apply, dotProduct, Fin.sum_univ_two,
        Matrix.conjTranspose_apply]
  have hRight : sourceFactor * sourceFactorᴴ * targetSupport = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [targetSupport, sourceFactor, Matrix.mul_apply, Matrix.vecMul_apply, dotProduct, Fin.sum_univ_two,
        Matrix.conjTranspose_apply]
  rw [(complex_gkls_single_leakage targetSupport 0 unitJump sourceFactor hQ hHerm hLeft hRight).1]
  norm_num [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMul_apply, dotProduct, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, targetSupport, sourceFactor, unitJump]
