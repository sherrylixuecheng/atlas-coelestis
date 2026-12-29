import CoelestisStatements.SolidState.PrimitiveRhombohedralHolohedry

/-! # SS-54 · Witnesses on both sides of the exceptional angle range -/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

example : (primitiveRhombohedralGram (1 : ℝ) (-2 / 5)).PosDef :=
  (primitive_rhombohedral_gram_posDef 1 (-2 / 5)).mpr ⟨by norm_num, by norm_num⟩

example : Nat.card {M : Matrix (Fin 3) (Fin 3) ℤ //
    (cpgCast M)ᵀ * primitiveRhombohedralGram 1 (3 / 4) * cpgCast M =
      primitiveRhombohedralGram 1 (3 / 4)} = 12 :=
  primitive_rhombohedral_gram_stabilizer_card 1 (3 / 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

example : Nat.card {M : Matrix (Fin 3) (Fin 3) ℤ //
    (cpgCast M)ᵀ * primitiveRhombohedralGram 1 (-2 / 5) * cpgCast M =
      primitiveRhombohedralGram 1 (-2 / 5)} = 12 :=
  primitive_rhombohedral_gram_stabilizer_card 1 (-2 / 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

private def cubicException : Matrix (Fin 3) (Fin 3) ℤ :=
  !![-1, 0, 0; 0, 1, 0; 0, 0, 1]

example :
    (cpgCast cubicException)ᵀ * primitiveRhombohedralGram 1 0 * cpgCast cubicException =
      primitiveRhombohedralGram 1 0 ∧
      ¬ ∃ p : Bool × Equiv.Perm (Fin 3), cubicException = rhombohedralSignedPermutation p := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [cubicException, primitiveRhombohedralGram, cpgCast_apply, Matrix.transpose_apply,
        Matrix.mul_apply, Fin.sum_univ_three]
  · decide +kernel

private def bodyCenteredException : Matrix (Fin 3) (Fin 3) ℤ :=
  !![-1, 0, 0; -1, 1, 0; -1, 0, 1]

example :
    (cpgCast bodyCenteredException)ᵀ * primitiveRhombohedralGram 1 (-1 / 3) *
        cpgCast bodyCenteredException = primitiveRhombohedralGram 1 (-1 / 3) ∧
      ¬ ∃ p : Bool × Equiv.Perm (Fin 3), bodyCenteredException = rhombohedralSignedPermutation p := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [bodyCenteredException, primitiveRhombohedralGram, cpgCast_apply, Matrix.transpose_apply,
        Matrix.mul_apply, Fin.sum_univ_three]
  · decide +kernel

private def faceCenteredException : Matrix (Fin 3) (Fin 3) ℤ :=
  !![-1, -1, -1; 0, 1, 0; 0, 0, 1]

example :
    (cpgCast faceCenteredException)ᵀ * primitiveRhombohedralGram 1 (1 / 2) *
        cpgCast faceCenteredException = primitiveRhombohedralGram 1 (1 / 2) ∧
      ¬ ∃ p : Bool × Equiv.Perm (Fin 3), faceCenteredException = rhombohedralSignedPermutation p := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [faceCenteredException, primitiveRhombohedralGram, cpgCast_apply, Matrix.transpose_apply,
        Matrix.mul_apply, Fin.sum_univ_three]
  · decide +kernel

end Coelestis.SolidState
