import CoelestisStatements.SolidState.CrystallographicPointGroups
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Fintype.Perm

/-!
# SS-54 · Integral isometries of a primitive rhombohedral Gram form

In the three primitive coordinates the Gram diagonal is `A` and every
off-diagonal entry is `B`. Positive definiteness is exactly
`A - B > 0` and `A + 2B > 0`. Exclude the three special ratios
`B/A = -1/3, 0, 1/2`.

The minimum squared Gram norm in a coset modulo twice the lattice
depends on the number of odd coordinates. Away from the nonzero
exceptional ratios, the three weight-one cosets are exactly the cosets
of minimum value `A`. Their minimizing vectors are the signed primitive
axes. Preservation of the nonzero cross terms forces all signs to agree,
giving twelve matrices. No irrationality hypothesis is needed.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

/-- The two-parameter symmetric Gram matrix in the primitive basis. -/
def primitiveRhombohedralGram {R : Type*} (A B : R) : Matrix (Fin 3) (Fin 3) R :=
  !![A, B, B; B, A, B; B, B, A]

/-- A coordinate permutation followed by an optional common sign change. -/
def rhombohedralSignedPermutation (p : Bool × Equiv.Perm (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => if i = p.2 j then (if p.1 then -1 else 1) else 0

/-- Exact positive-definiteness range for the primitive rhombohedral Gram form. -/
theorem primitive_rhombohedral_gram_posDef (A B : ℝ) :
    (primitiveRhombohedralGram A B).PosDef ↔ 0 < A - B ∧ 0 < A + 2 * B := by
  sorry

/-- In the positive-definite range outside the three exceptional ratios,
the integral Gram stabilizer consists exactly of the common-sign permutations. -/
theorem primitive_rhombohedral_gram_stabilizer (A B : ℝ)
    (hU : 0 < A - B) (hW : 0 < A + 2 * B)
    (hBCC : A + 3 * B ≠ 0) (hSC : B ≠ 0) (hFCC : A ≠ 2 * B)
    (M : Matrix (Fin 3) (Fin 3) ℤ) :
    (cpgCast M)ᵀ * primitiveRhombohedralGram A B * cpgCast M =
      primitiveRhombohedralGram A B ↔
      ∃ p : Bool × Equiv.Perm (Fin 3), M = rhombohedralSignedPermutation p := by
  sorry

/-- The full integral stabilizer in this range has cardinality twelve. -/
theorem primitive_rhombohedral_gram_stabilizer_card (A B : ℝ)
    (hU : 0 < A - B) (hW : 0 < A + 2 * B)
    (hBCC : A + 3 * B ≠ 0) (hSC : B ≠ 0) (hFCC : A ≠ 2 * B) :
    Nat.card {M : Matrix (Fin 3) (Fin 3) ℤ //
      (cpgCast M)ᵀ * primitiveRhombohedralGram A B * cpgCast M =
        primitiveRhombohedralGram A B} = 12 := by
  sorry

end Coelestis.SolidState
