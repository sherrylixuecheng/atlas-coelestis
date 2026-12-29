import CoelestisStatements.SolidState.CenteredCubicHolohedry

/-! # SS-55 · Actual pullbacks of a cubic reflection and both Gram orders -/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

private def conventionalReflection : Matrix (Fin 3) (Fin 3) ℤ :=
  !![-1, 0, 0; 0, 1, 0; 0, 0, 1]

example :
    centeredCubicPrimitiveMatrix false conventionalReflection =
      !![1, 0, 0; 1, 0, -1; 1, -1, 0] := by decide +kernel

example :
    centeredCubicPrimitiveMatrix true conventionalReflection =
      !![1, 1, 1; 0, 0, -1; 0, -1, 0] := by decide +kernel

example :
    Nat.card {M : Matrix (Fin 3) (Fin 3) ℤ //
      (cpgCast M)ᵀ * primitiveRhombohedralGram 1 (-(1 / 3)) * cpgCast M =
        primitiveRhombohedralGram 1 (-(1 / 3))} = 48 :=
  centered_cubic_gram_stabilizer_card false 1 zero_lt_one

example :
    Nat.card {M : Matrix (Fin 3) (Fin 3) ℤ //
      (cpgCast M)ᵀ * primitiveRhombohedralGram 1 (1 / 2) * cpgCast M =
        primitiveRhombohedralGram 1 (1 / 2)} = 48 :=
  centered_cubic_gram_stabilizer_card true 1 zero_lt_one

end Coelestis.SolidState
