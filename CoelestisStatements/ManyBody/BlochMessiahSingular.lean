import Mathlib

/-!
# MB-19 · Singular two-mode fermionic Bloch–Messiah decomposition

For two modes the CAR make V Uᵀ skew. Its determinant vanishes when U is
singular, so it is zero. Normalize a nonzero row of U to choose an input
unitary D. Then U D† and V Dᵀ have complementary column supports and sum
to an output unitary. If U vanishes both slots are holes. This complements
the invertible case MB-20 and makes no assertion for more than two modes.
-/

set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
namespace Coelestis.ManyBody

/-- A singular normal block forces the mixed contraction to vanish in dimension two. -/
theorem blochMessiah_twoMode_mixed_zero (U V : Matrix (Fin 2) (Fin 2) ℂ)
    (hdet : U.det = 0) (hPair : U * Vᵀ + V * Uᵀ = 0) :
    V * Uᵀ = 0 := by
  sorry

/-- With complementary real diagonal blocks P and I-P the right-hand factors
are D on annihilators and its entrywise conjugate on creators. -/
theorem blochMessiah_twoMode_of_singular (U V : Matrix (Fin 2) (Fin 2) ℂ)
    (hdet : U.det = 0) (hNormal : U * Uᴴ + V * Vᴴ = 1)
    (hPair : U * Vᵀ + V * Uᵀ = 0) :
    ∃ C D P : Matrix (Fin 2) (Fin 2) ℂ,
      C * Cᴴ = 1 ∧ D * Dᴴ = 1 ∧ (P = 0 ∨ P = !![1, 0; 0, 0]) ∧
      U = C * P * D ∧ V = C * (1 - P) * Dᴴᵀ := by
  sorry

end Coelestis.ManyBody
