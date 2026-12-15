import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# MB-20 · Two-mode fermionic Bloch–Messiah pairing with invertible normal block

Write the transformed annihilators as `b = U a + V a†` in a fixed orthonormal basis
of two fermionic modes. The two matrix equations are the canonical anticommutation
conditions, and `W` is a two-sided inverse of the normal block `U`.

Then `W V` is skew-symmetric. In two modes it already consists of one pairing block.
The normalization equation rescales `U` into a unitary matrix, which factors out
of both blocks. The pairing amplitude retains its complex phase so the input basis
can stay fixed. This is the nonsingular two-mode case of Bloch and Messiah (1962).
The arbitrary-mode block decomposition and singular normal blocks require further results.
-/

namespace Coelestis.ManyBody

open Matrix

/-- The antisymmetric pairing block of two fermionic modes. -/
def fermionPairBlock (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, z; -z, 0]

/-- The two CAR blocks have a common unitary factor and a normalized canonical pairing. -/
theorem blochMessiah_twoMode_of_inverse (U V W : Matrix (Fin 2) (Fin 2) ℂ)
    (hWU : W * U = 1) (hUW : U * W = 1)
    (hNormal : U * Uᴴ + V * Vᴴ = 1) (hPair : U * Vᵀ + V * Uᵀ = 0) :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℂ) (p : ℝ) (q : ℂ),
      C * Cᴴ = 1 ∧ 0 < p ∧ p ^ 2 + Complex.normSq q = 1 ∧
        U = C * ((p : ℂ) • 1) ∧ V = C * fermionPairBlock q := by
  sorry

end Coelestis.ManyBody
