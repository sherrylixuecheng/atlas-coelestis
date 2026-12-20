import Mathlib

/-!
# CM-14 · Quadratic residual of a Newton correction

A derivative that varies at most linearly along the correction segment
makes the nonlinear residual quadratic after the linearized equation is
solved. The derivative bound and right-inverse estimate of a specific
analytic KAM invariant-torus equation are separate inputs.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

/-- A bound on the change in derivative along the Newton step suffices for
a quadratic bound on the actual residual at the corrected point. -/
theorem kam_newton_residual_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (D : E → E →L[ℝ] F) (x y : E) (L B : ℝ)
    (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hDeriv : ∀ z ∈ segment ℝ x y, HasFDerivAt f (D z) z)
    (hLip : ∀ z ∈ segment ℝ x y, ‖D z - D x‖ ≤ L * ‖z - x‖)
    (hNewton : f x + D x (y - x) = 0) (hStep : ‖y - x‖ ≤ B * ‖f x‖) :
    ‖f y‖ ≤ L * B ^ 2 * ‖f x‖ ^ 2 := by
  have hDistance (z : E) (hz : z ∈ segment ℝ x y) : ‖z - x‖ ≤ ‖y - x‖ := by
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_right, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hBound (z : E) (hz : z ∈ segment ℝ x y) :
      ‖D z - D x‖ ≤ L * ‖y - x‖ :=
    (hLip z hz).trans (mul_le_mul_of_nonneg_left (hDistance z hz) hL)
  have hRem := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => (hDeriv z hz).hasFDerivWithinAt) hBound
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  rw [sub_sub, hNewton, sub_zero] at hRem
  calc
    ‖f y‖ ≤ (L * ‖y - x‖) * ‖y - x‖ := hRem
    _ ≤ (L * (B * ‖f x‖)) * (B * ‖f x‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hStep hL) hStep
        (norm_nonneg _) (mul_nonneg hL (mul_nonneg hB (norm_nonneg _)))
    _ = L * B ^ 2 * ‖f x‖ ^ 2 := by ring

end Coelestis.ClassicalMechanics
