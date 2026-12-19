import Mathlib

/-!
# PP-14 · Finite skew block normal form near a paired crossing

The finite mode space splits into a regular block and a crossing
block. A triangular change of basis of determinant one removes
the skew off-diagonal coupling and leaves the skew Schur complement
on the crossing block. For a two-dimensional crossing space this
complement is determined by one real signed coefficient, the
finite-dimensional ingredient of the Pfaffian sign argument.
Constructing the finite crossing reduction of the continuum
Dirac family and computing its mod-two index are separate.
-/

set_option autoImplicit false
open Matrix
open scoped Matrix

namespace Coelestis.ParticlePhysics

theorem su2_skew_block_congruence {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (B : Matrix ι ι ℝ) [Invertible B] (D : Matrix κ κ ℝ)
    (C : Matrix ι κ ℝ) (hB : Bᵀ = -B) (hD : Dᵀ = -D) :
    let K := -(⅟ B * C)
    let P := fromBlocks (1 : Matrix ι ι ℝ) K 0 (1 : Matrix κ κ ℝ)
    let Q := D - Cᵀ * K
    P.det = 1 ∧
      Pᵀ * fromBlocks B C (-Cᵀ) D * P = fromBlocks B 0 0 Q ∧
      Qᵀ = -Q := by
  sorry
theorem su2_skew_two_signed_coefficient (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hQ : Qᵀ = -Q) : Q = !![0, Q 0 1; -(Q 0 1), 0] := by
  sorry
end Coelestis.ParticlePhysics
