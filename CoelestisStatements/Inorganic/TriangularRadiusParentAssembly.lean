import CoelestisStatements.Inorganic.RadiusRatio
import Mathlib
set_option autoImplicit false
namespace Coelestis.Inorganic
theorem triangular_radius_parent_assembly {s rp rm : ℝ} (hrm : 0 < rm) (hrp : 0 ≤ rp)
    (hCation : ∀ j, sqDist 0 (triangleVertices s j) = (rp + rm) ^ 2)
    (hNoOverlap : ∀ j l, j ≠ l → (2 * rm) ^ 2 ≤ sqDist (triangleVertices s j) (triangleVertices s l))
    (hContact : ∃ j l, j ≠ l ∧ sqDist (triangleVertices s j) (triangleVertices s l) = (2 * rm) ^ 2) :
    rp / rm = 2 / Real.sqrt 3 - 1 := by
  exact triangular_limiting_ratio hrm hrp hCation hNoOverlap hContact
end Coelestis.Inorganic
