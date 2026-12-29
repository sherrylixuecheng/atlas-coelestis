import CoelestisStatements.SolidState.TriclinicIndependentHolohedry

/-!
# SS-53 · Primitive and base-centred monoclinic Gram stabilizers

The first two conventional axes span the oblique plane. The third is
perpendicular to that plane. Assume the three squared lengths and the
single planar inner product are linearly independent over the rationals.
Comparing the four elementary coefficient matrices forces one common
planar sign and one independent axial sign.

For the normalized centering offset (1,0,1) on the half grid, use the
primitive basis ((e₀+e₂)/2, e₁, (e₀−e₂)/2). The axial reflection exchanges
the first and third of these columns. The same four operations are
exhaustive in this primitive basis. Both forms admit a positive-definite
witness obtained from the rationally independent family in SS-52.

These are sufficient hypotheses on the two specified models.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

/-- Coefficients are ordered by the two planar squared lengths, the axial
squared length, and the planar off-diagonal. -/
def monoclinicGram {R : Type*} [Zero R] (g : Fin 4 → R) : Matrix (Fin 3) (Fin 3) R :=
  !![g 0, g 3, 0; g 3, g 1, 0; 0, 0, g 2]

/-- Twice the centered primitive basis in conventional coordinates. -/
def monoclinicCenteredBasisTwice : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, 1; 0, 2, 0; 1, 0, -1]

/-- Gram matrix in the centered primitive basis. -/
noncomputable def monoclinicCenteredGram (g : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let B := (1 / 2 : ℝ) • cpgCast monoclinicCenteredBasisTwice
  Bᵀ * monoclinicGram g * B

/-- The reflection through the oblique plane in conventional coordinates. -/
def monoclinicAxialReflection : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, 0; 0, 1, 0; 0, 0, -1]

/-- The same reflection exchanges the two half-diagonal basis vectors. -/
def monoclinicCenteredReflection : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 0, 1; 0, 1, 0; 1, 0, 0]

/-- Under rational independence, the primitive monoclinic Gram stabilizer
consists of identity, inversion, axial reflection, and its negative. -/
theorem monoclinic_primitive_gram_stabilizer (g : Fin 4 → ℝ) (hg : LinearIndependent ℚ g)
    (M : Matrix (Fin 3) (Fin 3) ℤ) :
    (cpgCast M)ᵀ * monoclinicGram g * cpgCast M = monoclinicGram g ↔
      M = 1 ∨ M = -1 ∨ M = monoclinicAxialReflection ∨ M = -monoclinicAxialReflection := by
  sorry

/-- Under the same condition, the centered primitive Gram stabilizer has
the four matrices obtained by sign and exchange of the half-diagonal axes. -/
theorem monoclinic_centered_gram_stabilizer (g : Fin 4 → ℝ) (hg : LinearIndependent ℚ g)
    (M : Matrix (Fin 3) (Fin 3) ℤ) :
    (cpgCast M)ᵀ * monoclinicCenteredGram g * cpgCast M = monoclinicCenteredGram g ↔
      M = 1 ∨ M = -1 ∨ M = monoclinicCenteredReflection ∨ M = -monoclinicCenteredReflection := by
  sorry

/-- The independence hypotheses have simultaneous positive-definite
witnesses for the primitive and centered models. -/
theorem monoclinic_gram_positive_independent_exists :
    ∃ g : Fin 4 → ℝ, LinearIndependent ℚ g ∧
      (monoclinicGram g).PosDef ∧ (monoclinicCenteredGram g).PosDef := by
  sorry

end Coelestis.SolidState
