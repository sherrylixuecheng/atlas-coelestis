import CoelestisStatements.SolidState.CrystallographicPointGroups

/-!
# SS-11 · Integral Gram stabilizer of a primitive hexagonal lattice

The basal vectors of the primitive basis have equal squared length `A`
and angle 120 degrees, and the perpendicular axis has squared length
`C`. The doubled Gram matrix has basal block `[[2A,-A],[-A,2A]]`
and axial entry `2C`. Both `A` and `C` are positive.

The integral Gram equations prevent mixing of the basal plane and axis.
When the axial length equals the basal length, the odd basal off-diagonal
in normalized doubled units still excludes axis mixing. The resulting
integer blocks give exactly the existing 24-matrix table for `6/mmm`.
This classifies the primitive Gram stabilizer rather than a selected bond
graph or a centering pattern. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

/-- Twice the Gram matrix in a primitive 120-degree hexagonal basis. -/
def primitiveHexagonalGram (A C : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2 * A, -A, 0; -A, 2 * A, 0; 0, 0, 2 * C]

/-- Every integral matrix preserving the Gram form belongs to the listed
hexagonal holohedry, for any pair of positive squared lengths. -/
theorem primitive_hexagonal_gram_stabilizer (A C : ℝ)
    (hA : 0 < A) (hC : 0 < C) (M : Matrix (Fin 3) (Fin 3) ℤ) :
    (cpgCast M)ᵀ * primitiveHexagonalGram A C * cpgCast M = primitiveHexagonalGram A C ↔
      M ∈ cpgHolo true := by
  sorry

/-- The full primitive hexagonal integral Gram stabilizer has order 24. -/
theorem primitive_hexagonal_gram_stabilizer_card (A C : ℝ)
    (hA : 0 < A) (hC : 0 < C) :
    Nat.card {M : Matrix (Fin 3) (Fin 3) ℤ // (cpgCast M)ᵀ * primitiveHexagonalGram A C *
      cpgCast M = primitiveHexagonalGram A C} = 24 := by
  sorry

end Coelestis.SolidState
