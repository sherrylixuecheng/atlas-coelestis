import CoelestisStatements.Inorganic.RadiusRatio
import Mathlib
set_option autoImplicit false
namespace Coelestis.Inorganic
theorem triangular_parent_no_overlap {s rp rm : ℝ} (hrm : 0 < rm) (hrp : 0 ≤ rp)
    (hCation : ∀ j, sqDist 0 (triangleVertices s j) = (rp + rm) ^ 2) :
    (∀ j l, j ≠ l → (2 * rm) ^ 2 ≤ sqDist (triangleVertices s j) (triangleVertices s l)) ↔
      2 / Real.sqrt 3 - 1 ≤ rp / rm := by
  exact triangular_noOverlap_iff hrm hrp hCation
end Coelestis.Inorganic
