import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp

/-!
# VR-17 · Wilson GF internal-coordinate mode correspondence

Let `C = B M^{-1/2}` give the differential of the internal coordinates
in mass-weighted displacement coordinates and `F` the internal force
matrix. The Cartesian and internal squared-frequency operators are
`Cᵀ F C` and `C Cᵀ F`. Multiplying the eigenvector equations proves
that the positive squared-frequency eigenspaces correspond even when
the internal coordinates are redundant. Zero modes need not correspond.
-/
namespace Coelestis.VibrationRotation

open Matrix

/-- Nonzero-frequency Cartesian eigenvectors lift to nonzero internal modes. -/
theorem wilsonGF_to_internal {I X : Type*} [Fintype I] [Fintype X]
    (C : Matrix I X ℝ) (F : Matrix I I ℝ) {ν : ℝ} (hν : ν ≠ 0)
    {x : X → ℝ} (hx : x ≠ 0) (hMode : (Cᵀ * F * C) *ᵥ x = ν • x) :
    C *ᵥ x ≠ 0 ∧ (C * Cᵀ * F) *ᵥ (C *ᵥ x) = ν • (C *ᵥ x) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec] at hMode
  refine ⟨?_, ?_⟩
  · intro hz
    rw [hz, mulVec_zero, mulVec_zero] at hMode
    apply hx
    funext i
    have hi := congrFun hMode.symm i
    exact (mul_eq_zero.mp hi).resolve_left hν
  · calc
      (C * Cᵀ * F) *ᵥ (C *ᵥ x) =
          C *ᵥ (Cᵀ *ᵥ (F *ᵥ (C *ᵥ x))) := by simp [Matrix.mul_assoc]
      _ = ν • (C *ᵥ x) := by rw [hMode, mulVec_smul]

/-- An internal mode lifts to the Cartesian mode; dividing the reverse map
by the squared frequency gives the inverse on that eigenspace. -/
theorem wilsonGF_to_cartesian {I X : Type*} [Fintype I] [Fintype X]
    (C : Matrix I X ℝ) (F : Matrix I I ℝ) {ν : ℝ} (hν : ν ≠ 0)
    {s : I → ℝ} (hs : s ≠ 0) (hMode : (C * Cᵀ * F) *ᵥ s = ν • s) :
    let x := ν⁻¹ • ((Cᵀ * F) *ᵥ s)
    x ≠ 0 ∧ (Cᵀ * F * C) *ᵥ x = ν • x ∧ C *ᵥ x = s := by
  dsimp only
  rw [Matrix.mul_assoc, ← mulVec_mulVec] at hMode
  have hInverse : C *ᵥ (ν⁻¹ • ((Cᵀ * F) *ᵥ s)) = s := by
    rw [mulVec_smul, hMode, smul_smul, inv_mul_cancel₀ hν, one_smul]
  refine ⟨?_, ?_, hInverse⟩
  · intro hz
    rw [hz, mulVec_zero] at hInverse
    exact hs hInverse.symm
  · rw [← mulVec_mulVec, hInverse, smul_smul, mul_inv_cancel₀ hν, one_smul]

end Coelestis.VibrationRotation
