import Coelestis.Bonding.LoewdinOrthogonalization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for CB-14

The input orbitals are the columns of the positive-definite real matrix
`A = [[2, 1], [1, 2]]`. Their overlap is nonzero. Here the positive square
root of the Gram matrix is `A` itself, so Löwdin orthogonalization returns
the identity frame with squared error 4. The competitor frame `Q = -1` is
orthonormal and different, so the closest-frame theorem applies; its squared
error is `9 + 1 + 1 + 9 = 20 > 4`.
-/

set_option autoImplicit false

open scoped MatrixOrder
open Matrix

namespace Coelestis.Bonding.LoewdinOrthogonalizationTest

private def row : Matrix (Fin 1) (Fin 2) ℝ := fun _ _ => 1

private noncomputable def A : Matrix (Fin 2) (Fin 2) ℝ := 1 + rowᴴ * row

private theorem A_posDef : A.PosDef :=
  PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self row)

private theorem gram_posDef : (Aᴴ * A).PosDef :=
  PosDef.conjTranspose_mul_self A A_posDef.mulVec_injective

-- Two nonorthogonal input columns and an explicit admissible orthonormal frame.
example : (Aᴴ * A).PosDef ∧ (Aᴴ * A) 0 1 = 4 ∧
    (1 : Matrix (Fin 2) (Fin 2) ℝ)ᴴ * 1 = 1 := by
  refine ⟨gram_posDef, ?_, by simp⟩
  rw [A_posDef.isHermitian.eq]
  norm_num [A, row, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Fin.sum_univ_two]

private theorem frame_eq : loewdinFrame A = 1 := by
  rw [loewdinFrame, A_posDef.isHermitian.eq, CFC.sqrt_mul_self _ A_posDef.posSemidef.nonneg]
  exact A.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det A).mp A_posDef.isUnit)

example : loewdinFrame A = 1 ∧ orbitalDistanceSq A (loewdinFrame A) = 4 := by
  refine ⟨frame_eq, ?_⟩
  rw [frame_eq]
  change ((1 - A)ᴴ * (1 - A)).trace = 4
  norm_num [A, row, Matrix.trace, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.one_apply, Fin.sum_univ_two]

/-- The orthonormality theorem applied to `A`. -/
example : (loewdinFrame A)ᴴ * loewdinFrame A = 1 := loewdinFrame_orthonormal A gram_posDef

/-- Known answer: the reflected frame `-1` is at squared distance 20 from `A`. -/
private theorem dist_neg_one : orbitalDistanceSq A (-1) = 20 := by
  change ((-1 - A)ᴴ * (-1 - A)).trace = 20
  norm_num [A, row, Matrix.trace, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.neg_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two]

/-- The closest-frame theorem applied to the competitor `Q = -1`: `4 < 20`. -/
example : orbitalDistanceSq A (loewdinFrame A) < 20 := by
  have h := loewdinFrame_closest A (-1) gram_posDef (by simp) (by
    rw [frame_eq]
    intro h
    have h00 := congrFun (congrFun h 0) 0
    norm_num at h00)
  rwa [dist_neg_one] at h

end Coelestis.Bonding.LoewdinOrthogonalizationTest
