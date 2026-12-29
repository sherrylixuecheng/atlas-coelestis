import CoelestisStatements.SolidState.CrystallographicPointGroups

/-!
# SS-51 · Integral Gram stabilizer of the primitive cubic lattice

The primitive axes are orthogonal with common positive squared length `A`.
An integer matrix preserves the real Gram matrix `A • 1` exactly when it
belongs to the 48-matrix `m-3m` table used by SS-20.

An integral orthogonal matrix induces an automorphism of Physlib's
nearest-neighbour hypercubic graph: its bonded displacement vectors
are exactly those with squared Euclidean length one. The upstream
point-stabilizer classification gives the upper bound of 48. SS-20
supplies 48 distinct Gram isometries, making its finite table exhaustive.

This identifies the primitive cubic case in its primitive basis.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

/-- At every positive cubic scale, the integer Gram stabilizer is exactly
the `m-3m` table of SS-20 in the primitive basis. -/
theorem primitive_cubic_gram_stabilizer (A : ℝ) (hA : 0 < A)
    (M : Matrix (Fin 3) (Fin 3) ℤ) :
    (cpgCast M)ᵀ * (A • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * cpgCast M =
      A • (1 : Matrix (Fin 3) (Fin 3) ℝ) ↔ M ∈ cpgHolo false := by
  sorry

/-- The full primitive cubic integral Gram stabilizer has order 48. -/
theorem primitive_cubic_gram_stabilizer_card (A : ℝ) (hA : 0 < A) :
    Nat.card {M : Matrix (Fin 3) (Fin 3) ℤ // (cpgCast M)ᵀ *
      (A • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * cpgCast M =
        A • (1 : Matrix (Fin 3) (Fin 3) ℝ)} = 48 := by
  sorry

end Coelestis.SolidState
