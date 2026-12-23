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
  sorry

end Coelestis.ClassicalMechanics
