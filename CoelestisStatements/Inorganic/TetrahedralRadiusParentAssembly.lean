import CoelestisStatements.Inorganic.RadiusRatio
import Mathlib
set_option autoImplicit false
namespace Coelestis.Inorganic
theorem tetrahedral_radius_parent_assembly {s rp rm : ℝ} (hrm : 0 < rm) (hrp : 0 ≤ rp)
    (hCation : ∀ j, sqDist 0 (tetrahedronVertices s j) = (rp + rm) ^ 2)
    (hNoOverlap : ∀ j l, j ≠ l → (2 * rm) ^ 2 ≤ sqDist (tetrahedronVertices s j) (tetrahedronVertices s l))
    (hContact : ∃ j l, j ≠ l ∧ sqDist (tetrahedronVertices s j) (tetrahedronVertices s l) = (2 * rm) ^ 2) :
    rp / rm = Real.sqrt (3 / 2) - 1 := by
  exact tetrahedral_limiting_ratio hrm hrp hCation hNoOverlap hContact
end Coelestis.Inorganic
