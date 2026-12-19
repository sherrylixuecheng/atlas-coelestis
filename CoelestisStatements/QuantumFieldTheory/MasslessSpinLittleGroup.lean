import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Spin little group of a null momentum (QF-02 supplement)

The canonical future null momentum is represented by a nonzero rank-one
Hermitian matrix in the two-spinor model. Its stabilizer under
`P ↦ A P A†` in SL(2,ℂ) consists of upper-triangular matrices with
unit-modulus first diagonal entry, conjugate second diagonal entry, and
unrestricted upper-right entry. The induced irreducible representations
and classification of every momentum orbit remain open.
-/

open Matrix MatrixGroups

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false


/-- Canonical future null momentum in the Hermitian spinor model. -/
def spinNullMomentum : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

/-- Entrywise classification of the spin little group at the canonical null momentum. -/
theorem spinNullMomentum_stabilizer_iff (A : SL(2, ℂ)) :
    A.val * spinNullMomentum * A.valᴴ = spinNullMomentum ↔
      A.val 1 0 = 0 ∧ A.val 0 0 * star (A.val 0 0) = 1 ∧
        A.val 1 1 = star (A.val 0 0) := by
  sorry

/-- Null stabilizers with unit diagonal act by complex translations and compose by addition. -/
theorem spinNullMomentum_translation_comp (z w : ℂ) :
    (!![1, z; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, w; 0, 1] =
      !![1, z + w; 0, 1] := by
  sorry

end Coelestis.QuantumFieldTheory
