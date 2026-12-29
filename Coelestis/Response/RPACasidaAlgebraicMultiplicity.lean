import Coelestis.Response.RPAStability
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # RS-09 · Algebraic multiplicities of finite RPA frequencies

For real finite RPA blocks with positive-definite difference block, the
Casida similarity yields the characteristic polynomial of the actual RPA
matrix by substituting X² into the actual Casida characteristic polynomial.
A division-free block determinant identity includes the zero frequency and
empty index types. After complexification, factoring at the squared frequency
gives twice the Casida algebraic multiplicity at zero and the same algebraic
multiplicity at every nonzero frequency. Reality of the frequencies and Jordan
form are separate questions. -/

set_option autoImplicit false

open Matrix Polynomial
open scoped MatrixOrder

namespace Coelestis.Response

variable {m : Type*} [Fintype m] [DecidableEq m]

-- The block rotation has determinant one because it is a product of three
-- unit triangular block matrices. The remaining Schur complement uses I.
private theorem det_casida_characteristic_block {R : Type*} [CommRing R]
    (D : Matrix m m R) (z : R) :
    (fromBlocks (z • (1 : Matrix m m R)) (-1) (-D) (z • (1 : Matrix m m R))).det =
      (z ^ 2 • (1 : Matrix m m R) - D).det := by
  let U : Matrix (m ⊕ m) (m ⊕ m) R := fromBlocks (1 : Matrix m m R) 1 0 1
  let L : Matrix (m ⊕ m) (m ⊕ m) R := fromBlocks (1 : Matrix m m R) 0 (-1) 1
  let J : Matrix (m ⊕ m) (m ⊕ m) R := fromBlocks (0 : Matrix m m R) 1 (-1) 0
  let M : Matrix (m ⊕ m) (m ⊕ m) R :=
    fromBlocks (z • (1 : Matrix m m R)) (-1) (-D) (z • (1 : Matrix m m R))
  have hJ : J = U * L * U := by
    simp [J, U, L, fromBlocks_multiply]
  have hDetJ : J.det = 1 := by
    rw [hJ, Matrix.det_mul, Matrix.det_mul]
    simp [U, L]
  have hMJ : M * J = fromBlocks (1 : Matrix m m R) (z • (1 : Matrix m m R))
      (-(z • (1 : Matrix m m R))) (-D) := by
    simp [M, J, fromBlocks_multiply]
  have hSquare : (z • (1 : Matrix m m R)) * (z • (1 : Matrix m m R)) =
      z ^ 2 • (1 : Matrix m m R) := by
    simp [smul_smul, pow_two]
  change M.det = _
  calc
    M.det = (M * J).det := by rw [Matrix.det_mul, hDetJ, mul_one]
    _ = (z ^ 2 • (1 : Matrix m m R) - D).det := by
      rw [hMJ, det_fromBlocks_one₁₁, Matrix.neg_mul, hSquare, sub_neg_eq_add, neg_add_eq_sub]

private theorem charpoly_casida_characteristic_block (D : Matrix m m ℝ) :
    (fromBlocks (0 : Matrix m m ℝ) 1 D 0).charpoly = D.charpoly.comp (X ^ 2) := by
  apply Polynomial.funext
  intro z
  rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X,
    Matrix.eval_charpoly, Matrix.eval_charpoly]
  simp only [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
  have hBlock : z • (1 : Matrix (m ⊕ m) (m ⊕ m) ℝ) -
      fromBlocks (0 : Matrix m m ℝ) 1 D 0 =
      fromBlocks (z • (1 : Matrix m m ℝ)) (-1) (-D) (z • (1 : Matrix m m ℝ)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.fromBlocks]
  rw [hBlock, det_casida_characteristic_block]

/-- The finite real RPA characteristic polynomial is the Casida characteristic
polynomial evaluated at the square of the spectral variable. -/
theorem rpa_charpoly_eq_casida_comp_sq (A B : Matrix m m ℝ)
    (hS : (A - B).PosDef) :
    (QM.ManyBody.rpaMatrix A B).charpoly =
      (QM.ManyBody.casidaMatrix A B).charpoly.comp (X ^ 2) := by
  let J := CFC.sqrt (A - B)
  let T := fromBlocks J⁻¹ J⁻¹ J (-J)
  let R := QM.ManyBody.rpaMatrix A B
  let D := QM.ManyBody.casidaMatrix A B
  let K : Matrix (m ⊕ m) (m ⊕ m) ℝ := fromBlocks (0 : Matrix m m ℝ) 1 D 0
  have hInter : IsUnit T ∧ T * R = K * T := rpa_casida_intertwining hS
  have hDet : T.det ≠ 0 := ((isUnit_iff_isUnit_det T).mp hInter.1).ne_zero
  exact (Matrix.charpoly_eq_of_mul_eq_mul hDet hInter.2.symm).symm.trans
    (charpoly_casida_characteristic_block D)

/-- The same polynomial identity for the complexified physical matrices. -/
theorem rpa_complex_charpoly_eq_casida_comp_sq (A B : Matrix m m ℝ)
    (hS : (A - B).PosDef) :
    ((QM.ManyBody.rpaMatrix A B).map Complex.ofReal).charpoly =
      ((QM.ManyBody.casidaMatrix A B).map Complex.ofReal).charpoly.comp (X ^ 2) := by
  change ((QM.ManyBody.rpaMatrix A B).map Complex.ofRealHom).charpoly =
    ((QM.ManyBody.casidaMatrix A B).map Complex.ofRealHom).charpoly.comp (X ^ 2)
  rw [Matrix.charpoly_map, Matrix.charpoly_map, rpa_charpoly_eq_casida_comp_sq A B hS,
    Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X]

private theorem rootMultiplicity_comp_sq (p : ℂ[X]) (hp : p ≠ 0) (ω : ℂ) :
    (p.comp (X ^ 2)).rootMultiplicity ω =
      (if ω = 0 then 2 else 1) * p.rootMultiplicity (ω ^ 2) := by
  let k := p.rootMultiplicity (ω ^ 2)
  obtain ⟨q, hFactor, hNoRoot⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp (ω ^ 2)
  have hEval : q.eval (ω ^ 2) ≠ 0 := by
    rwa [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot] at hNoRoot
  have hQEval : (q.comp (X ^ 2)).eval ω ≠ 0 := by
    simpa only [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X] using hEval
  have hComp : p.comp (X ^ 2) = (X ^ 2 - C (ω ^ 2)) ^ k * q.comp (X ^ 2) := by
    conv_lhs => rw [hFactor]
    rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.C_comp]
  change (p.comp (X ^ 2)).rootMultiplicity ω = (if ω = 0 then 2 else 1) * k
  rw [hComp]
  by_cases hω : ω = 0
  · have hZero : (X ^ 2 - C (ω ^ 2)) ^ k = (X - C ω) ^ (2 * k) := by
      rw [hω, zero_pow (by decide : (2 : ℕ) ≠ 0), Polynomial.C_0, sub_zero, sub_zero, pow_mul]
    rw [ite_eq_left hω, hZero, mul_comm, Polynomial.rootMultiplicity_mul_X_sub_C_pow]
    · rw [Polynomial.rootMultiplicity_eq_zero (show ¬ (q.comp (X ^ 2)).IsRoot ω from hQEval),
        zero_add]
    · exact fun h => hQEval (by rw [h, Polynomial.eval_zero])
  · have hDiff : X ^ 2 - C (ω ^ 2) = (X - C ω) * (X - C (-ω)) := by
      rw [map_pow, map_neg]
      ring
    have hOtherEval : ((X - C (-ω)) ^ k * q.comp (X ^ 2)).eval ω ≠ 0 := by
      rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C]
      exact mul_ne_zero (pow_ne_zero _ (by intro h; apply hω; linear_combination h / 2)) hQEval
    have hOther : (X - C (-ω)) ^ k * q.comp (X ^ 2) ≠ 0 :=
      fun h => hOtherEval (by rw [h, Polynomial.eval_zero])
    rw [ite_eq_right hω, one_mul, hDiff, mul_pow, mul_assoc, mul_comm ((X - C ω) ^ k),
      Polynomial.rootMultiplicity_mul_X_sub_C_pow hOther,
      Polynomial.rootMultiplicity_eq_zero (show ¬ ((X - C (-ω)) ^ k *
        q.comp (X ^ 2)).IsRoot ω from hOtherEval), zero_add]

/-- At zero the algebraic multiplicity doubles. At any other complex frequency
it equals that of the squared frequency in the Casida matrix, with both sides
zero off the spectrum. -/
theorem rpa_complex_rootMultiplicity (A B : Matrix m m ℝ)
    (hS : (A - B).PosDef) (ω : ℂ) :
    (((QM.ManyBody.rpaMatrix A B).map Complex.ofReal).charpoly).rootMultiplicity ω =
      (if ω = 0 then 2 else 1) *
        (((QM.ManyBody.casidaMatrix A B).map Complex.ofReal).charpoly).rootMultiplicity (ω ^ 2) := by
  rw [rpa_complex_charpoly_eq_casida_comp_sq A B hS]
  exact rootMultiplicity_comp_sq _ (Matrix.charpoly_monic _).ne_zero ω

end Coelestis.Response
