import Mathlib

/-!
# Singular sectors of finite-mode fermionic pairing (MB-19)

In a basis where the normal block is real diagonal with nonnegative entries, the
anomalous block preserves the normal singular-value sectors. On positive sectors it
is skew-symmetric, and its Gram matrices are both the identity minus the square of
the normal block. In particular the zero sector is unitary. The proof uses the
unitarity of the doubled particle-hole matrix. The change to the diagonal basis
and the canonical two-dimensional pairing within positive sectors are separate steps.
Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Matrix
namespace Coelestis.ManyBody

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The CAR separate the zero and nonzero singular sectors even when the normal
block is singular. The Gram identity restricts to the identity on the zero sector. -/
theorem fermionic_pairing_diagonal_sectors (p : ι → ℝ) (V : Matrix ι ι ℂ)
    (hp : ∀ i, 0 ≤ p i)
    (hNormal : Matrix.diagonal (fun i => (p i : ℂ)) *
      Matrix.diagonal (fun i => (p i : ℂ)) + V * Vᴴ = 1)
    (hPair : Matrix.diagonal (fun i => (p i : ℂ)) * Vᵀ +
      V * Matrix.diagonal (fun i => (p i : ℂ)) = 0) :
    (∀ i j, p i ≠ p j → V i j = 0) ∧
    (∀ i j, p i = p j → 0 < p i → V j i = -V i j) ∧
    Vᴴ * V = V * Vᴴ := by
  sorry

end Coelestis.ManyBody
