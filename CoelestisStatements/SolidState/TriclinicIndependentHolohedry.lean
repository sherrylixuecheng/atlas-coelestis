import CoelestisStatements.SolidState.CrystallographicPointGroups
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# SS-52 · Integral Gram stabilizer for a rationally independent triclinic Gram form

The diagonal entries are the first three coefficients and the symmetric
off-diagonal entries are the other three. If all six are linearly
independent over the rationals, an integral Gram isometry must preserve
each of the six elementary symmetric matrices. The diagonal forms force
independent axis signs and the off-diagonal forms force the signs to
agree. The stabilizer is exactly the identity and inversion.

This sufficient condition has positive-definite witnesses. For any
transcendental real number between zero and one quarter, use its first
six powers as coefficients. The field assumption concerns independence
of these six real numbers, not independence of lattice vectors. The
result does not classify all triclinic forms. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

/-- The symmetric matrix with coefficients ordered as 00, 11, 22, 01, 02, 12. -/
def triclinicGram {R : Type*} (g : Fin 6 → R) : Matrix (Fin 3) (Fin 3) R :=
  !![g 0, g 3, g 4; g 3, g 1, g 5; g 4, g 5, g 2]

/-- Rational independence of the six entries forces the full integer
Gram stabilizer to be exactly the identity and inversion. -/
theorem triclinic_gram_stabilizer (g : Fin 6 → ℝ) (hg : LinearIndependent ℚ g)
    (M : Matrix (Fin 3) (Fin 3) ℤ) :
    (cpgCast M)ᵀ * triclinicGram g * cpgCast M = triclinicGram g ↔ M = 1 ∨ M = -1 := by
  sorry

/-- The first six powers of a suitable real parameter give a genuine
positive-definite Gram witness with rationally independent coefficients. -/
theorem triclinic_gram_positive_independent_exists :
    ∃ t : ℝ, 0 < t ∧ t < 1 / 4 ∧
      LinearIndependent ℚ (fun i : Fin 6 => t ^ (i : ℕ)) ∧
      (triclinicGram (fun i : Fin 6 => t ^ (i : ℕ))).PosDef := by
  sorry

end Coelestis.SolidState
