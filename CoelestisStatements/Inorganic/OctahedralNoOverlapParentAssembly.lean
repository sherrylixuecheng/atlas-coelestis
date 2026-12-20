import CoelestisStatements.Inorganic.RadiusRatio
import Mathlib
set_option autoImplicit false
namespace Coelestis.Inorganic
theorem octahedral_parent_no_overlap {s rp rm : ℝ} (hrm : 0 < rm) (hrp : 0 ≤ rp)
    (hCation : ∀ j, sqDist 0 (octahedronVertices s j) = (rp + rm) ^ 2) :
    (∀ j l, j ≠ l → (2 * rm) ^ 2 ≤ sqDist (octahedronVertices s j) (octahedronVertices s l)) ↔
      Real.sqrt 2 - 1 ≤ rp / rm := by
  exact octahedral_noOverlap_iff hrm hrp hCation
end Coelestis.Inorganic
