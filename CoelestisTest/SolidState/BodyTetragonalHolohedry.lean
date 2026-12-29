import CoelestisStatements.SolidState.BodyTetragonalHolohedry

/-! Checks for the BCT coordinate model and its three nonempty metric regimes. -/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

example : bodyTetragonalGram 3 0 1 = 1 := by
  norm_num [bodyTetragonalGram, centeredCubicBasisTwice, cpgCast_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_three]

example : bodyTetragonalCubicCoordinates true
    (!![0, 1, 0; 1, 0, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℤ) =
      !![1, 1, 1; 0, 0, -1; 0, -1, 0] := by decide +kernel

example :
    Nat.card {M : Matrix (Fin 3) (Fin 3) ℤ //
      (cpgCast M)ᵀ * bodyTetragonalGram 3 * cpgCast M = bodyTetragonalGram 3} = 16 := by
  simpa using body_tetragonal_gram_stabilizer_card 3 (by norm_num)

example (fcc : Bool) :
    let t : ℝ := if fcc then 2 else 1
    Nat.card {M : Matrix (Fin 3) (Fin 3) ℤ //
      (cpgCast M)ᵀ * bodyTetragonalGram t * cpgCast M = bodyTetragonalGram t} = 48 := by
  cases fcc
  · simpa using body_tetragonal_gram_stabilizer_card 1 (by norm_num)
  · simpa using body_tetragonal_gram_stabilizer_card 2 (by norm_num)

end Coelestis.SolidState
