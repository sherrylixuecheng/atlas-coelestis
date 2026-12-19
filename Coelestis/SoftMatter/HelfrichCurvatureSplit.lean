import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Isotropic curvature energy and Helfrich splitting (PS-20)

For a symmetric quadratic polynomial in the two principal curvatures, match
the squared mean curvature, linear mean curvature, and Gaussian curvature
coefficients after completing the square. This is the local constitutive
calculation. A global Gauss–Bonnet assertion is separate.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- A symmetric curvature polynomial is a Helfrich density plus a constant. -/
theorem helfrich_curvature_polynomial (a b c k₁ k₂ : ℝ) (ha : a ≠ 0) :
    a * (k₁ ^ 2 + k₂ ^ 2) + b * k₁ * k₂ + c * (k₁ + k₂) =
      a * (k₁ + k₂ - (-c / (2 * a))) ^ 2 +
        (b - 2 * a) * (k₁ * k₂) - c ^ 2 / (4 * a) := by
  field_simp [ha]
  ring

end Coelestis.SoftMatter
