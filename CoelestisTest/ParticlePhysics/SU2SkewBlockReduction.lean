import Coelestis.ParticlePhysics.SU2SkewBlockReduction

/-! PP-14 checks. Regular block `B = [[0, 1], [−1, 0]]` (skew, inverse
`[[0, −1], [1, 0]]`), crossing block `D = [[0, 3], [−3, 0]]` and coupling
`C = 1`. The congruence theorem applies, and the skew Schur complement is
`Q = D + B⁻¹ = [[0, 2], [−2, 0]]`, with signed coefficient `Q 0 1 = 2`. -/

set_option autoImplicit false
namespace Coelestis.ParticlePhysics.SU2SkewBlockReductionTest

open Matrix
open scoped Matrix

noncomputable def su2B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

noncomputable def su2D : Matrix (Fin 2) (Fin 2) ℝ := !![0, 3; -3, 0]

noncomputable instance su2BInvertible : Invertible su2B where
  invOf := !![0, -1; 1, 0]
  invOf_mul_self := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [su2B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  mul_invOf_self := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [su2B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem su2B_skew : su2Bᵀ = -su2B := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [su2B]

theorem su2D_skew : su2Dᵀ = -su2D := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [su2D]

/-- Witness: invertible skew `B`, skew `D` and a nonzero coupling `C = 1`. -/
example := su2_skew_block_congruence su2B su2D (1 : Matrix (Fin 2) (Fin 2) ℝ)
  su2B_skew su2D_skew

/-- Known answer: the Schur complement `D − Cᵀ(−B⁻¹C)` is `[[0, 2], [−2, 0]]`. -/
theorem su2_schur_value :
    su2D - (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * -(⅟ su2B * 1) = !![0, 2; -2, 0] := by
  have hInv : ⅟ su2B = !![0, -1; 1, 0] := rfl
  rw [hInv]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [su2D]

/-- The two-dimensional normal form reads off the signed coefficient `2`. -/
example : su2D - (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * -(⅟ su2B * 1) =
    !![0, (2 : ℝ); -2, 0] := by
  rw [su2_skew_two_signed_coefficient _
    ((su2_skew_block_congruence su2B su2D (1 : Matrix (Fin 2) (Fin 2) ℝ)
      su2B_skew su2D_skew).2.2), su2_schur_value]
  norm_num

end Coelestis.ParticlePhysics.SU2SkewBlockReductionTest
