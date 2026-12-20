import Coelestis.Inorganic.RadiusRatio
set_option autoImplicit false
namespace Coelestis.Inorganic
/-- Human reference: radius-ratio geometry is the classical coordination
polyhedron construction; see Pauling, J. Am. Chem. Soc. 51 (1929), 1010,
https://doi.org/10.1021/ja01379a006. -/
theorem cubic_radius_parent_assembly {s rp rm : ℝ} (hrm : 0 < rm) (hrp : 0 ≤ rp)
    (hCation : ∀ j, sqDist 0 (cubeVertices s j) = (rp + rm) ^ 2)
    (hNoOverlap : ∀ j l, j ≠ l → (2 * rm) ^ 2 ≤ sqDist (cubeVertices s j) (cubeVertices s l))
    (hContact : ∃ j l, j ≠ l ∧ sqDist (cubeVertices s j) (cubeVertices s l) = (2 * rm) ^ 2) :
    rp / rm = Real.sqrt 3 - 1 :=
  cubic_limiting_ratio hrm hrp hCation hNoOverlap hContact
end Coelestis.Inorganic
