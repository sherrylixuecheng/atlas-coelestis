import CoelestisStatements.SolidState.PrimitiveCubicHolohedry

/-! # SS-51 · An axis permutation, a shear, and the cubic order -/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

private def signedCycle : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 0, -1; 1, 0, 0; 0, 1, 0]

example : (cpgCast signedCycle)ᵀ * ((4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *
      cpgCast signedCycle = (4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  (primitive_cubic_gram_stabilizer 4 (by norm_num) signedCycle).mpr (by decide +kernel)

private def shear : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 1, 0; 0, 1, 0; 0, 0, 1]

example : ¬ ((cpgCast shear)ᵀ * ((1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *
      cpgCast shear = (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  rw [primitive_cubic_gram_stabilizer 1 zero_lt_one]
  decide +kernel

example : Nat.card {M : Matrix (Fin 3) (Fin 3) ℤ // (cpgCast M)ᵀ *
      ((4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * cpgCast M =
        (4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)} = 48 :=
  primitive_cubic_gram_stabilizer_card 4 (by norm_num)

end Coelestis.SolidState
