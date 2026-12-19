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
  sorry

/-- An internal mode lifts to the Cartesian mode; dividing the reverse map
by the squared frequency gives the inverse on that eigenspace. -/
theorem wilsonGF_to_cartesian {I X : Type*} [Fintype I] [Fintype X]
    (C : Matrix I X ℝ) (F : Matrix I I ℝ) {ν : ℝ} (hν : ν ≠ 0)
    {s : I → ℝ} (hs : s ≠ 0) (hMode : (C * Cᵀ * F) *ᵥ s = ν • s) :
    let x := ν⁻¹ • ((Cᵀ * F) *ᵥ s)
    x ≠ 0 ∧ (Cᵀ * F * C) *ᵥ x = ν • x ∧ C *ᵥ x = s := by
  sorry

end Coelestis.VibrationRotation
