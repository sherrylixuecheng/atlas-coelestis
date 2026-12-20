import Coelestis.Inorganic.RadiusRatio
set_option autoImplicit false
namespace Coelestis.Inorganic
/-- Human reference: Pauling's radius-ratio coordination geometry, JACS 51
(1929), 1010, https://doi.org/10.1021/ja01379a006. -/
theorem tetrahedral_parent_no_overlap {s rp rm : ℝ} (hrm : 0 < rm) (hrp : 0 ≤ rp)
    (hCation : ∀ j, sqDist 0 (tetrahedronVertices s j) = (rp + rm) ^ 2) :
    (∀ j l, j ≠ l → (2 * rm) ^ 2 ≤ sqDist (tetrahedronVertices s j) (tetrahedronVertices s l)) ↔
      Real.sqrt (3 / 2) - 1 ≤ rp / rm :=
  tetrahedral_noOverlap_iff hrm hrp hCation
end Coelestis.Inorganic
