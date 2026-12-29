import Coelestis.SolidState.PrimitiveHexagonalHolohedry

open Coelestis.SolidState
open scoped Matrix

/-- A shortened axial direction still permits the basal sixfold rotation. -/
example :
    (cpgCast !![1, -1, 0; 1, 0, 0; 0, 0, 1])ᵀ * primitiveHexagonalGram 4 1 *
      cpgCast !![1, -1, 0; 1, 0, 0; 0, 0, 1] = primitiveHexagonalGram 4 1 :=
  (primitive_hexagonal_gram_stabilizer 4 1 (by norm_num) (by norm_num) _).mpr (by decide)

/-- The elongated axial direction gives the same 24 matrices. -/
example : Nat.card {M : Matrix (Fin 3) (Fin 3) ℤ // (cpgCast M)ᵀ *
    primitiveHexagonalGram 1 4 * cpgCast M = primitiveHexagonalGram 1 4} = 24 :=
  primitive_hexagonal_gram_stabilizer_card 1 4 (by norm_num) (by norm_num)

/-- Equal axial and basal vector lengths do not allow their interchange:
the 120-degree basal angle distinguishes them. -/
example :
    (cpgCast !![0, 0, 1; 0, 1, 0; 1, 0, 0])ᵀ * primitiveHexagonalGram 1 1 *
      cpgCast !![0, 0, 1; 0, 1, 0; 1, 0, 0] ≠ primitiveHexagonalGram 1 1 := by
  intro h
  have hm := (primitive_hexagonal_gram_stabilizer 1 1 (by norm_num) (by norm_num) _).mp h
  exact (by decide : (!![0, 0, 1; 0, 1, 0; 1, 0, 0] : Matrix (Fin 3) (Fin 3) ℤ) ∉ cpgHolo true) hm
