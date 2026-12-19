import Mathlib

/-!
# Pairing coordinates for invertible fermionic transformations (MB-19)

With invertible normal block U, the anomalous block is U times a complex
skew-symmetric matrix Z. The normal CAR fix the inverse Gram matrix U⁻¹(U⁻¹)ᴴ
as 1 + ZZᴴ. In odd dimension the skew pairing coordinate has zero determinant,
so the anomalous block cannot be invertible. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Matrix
namespace Coelestis.ManyBody

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Arbitrary-mode reduction of nonsingular normal CAR to skew pairing coordinates. -/
theorem fermionic_pairing_coordinates (U V W : Matrix ι ι ℂ)
    (hWU : W * U = 1) (hUW : U * W = 1)
    (hNormal : U * Uᴴ + V * Vᴴ = 1) (hPair : U * Vᵀ + V * Uᵀ = 0) :
    let Z := W * V
    V = U * Z ∧ Zᵀ = -Z ∧ 1 + Z * Zᴴ = W * Wᴴ := by
  sorry

/-- With an odd mode count and an invertible normal block, at least one anomalous
singular value vanishes. -/
theorem fermionic_pairing_det_zero_of_odd (U V W : Matrix ι ι ℂ)
    (hWU : W * U = 1) (hUW : U * W = 1)
    (hNormal : U * Uᴴ + V * Vᴴ = 1) (hPair : U * Vᵀ + V * Uᵀ = 0)
    (hOdd : Odd (Fintype.card ι)) : V.det = 0 := by
  sorry

end Coelestis.ManyBody
