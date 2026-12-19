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
  dsimp only
  have ht : Uᵀ * Wᵀ = 1 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hWU
  have hh : Uᴴ * Wᴴ = 1 := by
    simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hWU
  refine ⟨by rw [← mul_assoc, hUW, one_mul], ?_, ?_⟩
  · have h := congrArg (fun T => W * T * Wᵀ) hPair
    change W * (U * Vᵀ + V * Uᵀ) * Wᵀ = W * 0 * Wᵀ at h
    rw [mul_add, ← mul_assoc W U, hWU, one_mul, add_mul, ← mul_assoc W V, mul_assoc (W * V), ht,
      mul_one, mul_zero, zero_mul] at h
    rw [Matrix.transpose_mul]
    exact eq_neg_of_add_eq_zero_left h
  · have h := congrArg (fun T => W * T * Wᴴ) hNormal
    change W * (U * Uᴴ + V * Vᴴ) * Wᴴ = W * 1 * Wᴴ at h
    rw [mul_add, ← mul_assoc W U, hWU, one_mul, add_mul, hh, mul_one] at h
    simpa only [Matrix.conjTranspose_mul, mul_assoc] using h

/-- With an odd mode count and an invertible normal block, at least one anomalous
singular value vanishes. -/
theorem fermionic_pairing_det_zero_of_odd (U V W : Matrix ι ι ℂ)
    (hWU : W * U = 1) (hUW : U * W = 1)
    (hNormal : U * Uᴴ + V * Vᴴ = 1) (hPair : U * Vᵀ + V * Uᵀ = 0)
    (hOdd : Odd (Fintype.card ι)) : V.det = 0 := by
  obtain ⟨hV, hSkew, _⟩ := fermionic_pairing_coordinates U V W hWU hUW hNormal hPair
  have hz : (W * V).det = 0 := by
    have he := congrArg Matrix.det hSkew
    rw [Matrix.det_transpose, Matrix.det_neg, hOdd.neg_one_pow, neg_one_mul] at he
    linear_combination he / 2
  calc
    V.det = (U * (W * V)).det := congrArg Matrix.det hV
    _ = 0 := by rw [Matrix.det_mul, hz, mul_zero]

end Coelestis.ManyBody
