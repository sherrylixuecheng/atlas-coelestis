import Coelestis.Inorganic.RadiusRatio
set_option autoImplicit false
namespace Coelestis.Inorganic
/-- Human reference: Pauling's radius-ratio geometry, JACS 51 (1929), 1010,
https://doi.org/10.1021/ja01379a006. -/
theorem triangular_radius_parent_assembly {s rp rm : ℝ} (hrm : 0 < rm) (hrp : 0 ≤ rp)
    (hCation : ∀ j, sqDist 0 (triangleVertices s j) = (rp + rm) ^ 2)
    (hNoOverlap : ∀ j l, j ≠ l → (2 * rm) ^ 2 ≤ sqDist (triangleVertices s j) (triangleVertices s l))
    (hContact : ∃ j l, j ≠ l ∧ sqDist (triangleVertices s j) (triangleVertices s l) = (2 * rm) ^ 2) :
    rp / rm = 2 / Real.sqrt 3 - 1 :=
  triangular_limiting_ratio hrm hrp hCation hNoOverlap hContact
end Coelestis.Inorganic
