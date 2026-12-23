import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

/-!
# IC-13 · Radius-ratio rule: limiting cation/anion radius ratios from contact geometry

**Theory.** In the hard-sphere picture of an ionic crystal (Pauling's first rule), a cation of
radius `r⁺` is surrounded by anions of radius `r⁻` whose centres sit at the vertices of a
coordination polyhedron centred on the cation. With every anion touching the cation, the anions
do not overlap exactly when `r⁺/r⁻` is at least a limiting value, and at the limiting value the
anions also touch each other. The limiting ratios are
`2/√3 − 1` (triangular, CN 3), `√(3/2) − 1` (tetrahedral, CN 4), `√2 − 1` (octahedral, CN 6) and
`√3 − 1` (cubic, CN 8).

**Setting and assumptions.** Ions are rigid spheres in Euclidean three-space (`sqDist` is the
squared Euclidean distance on `Fin 3 → ℝ`). The coordination polyhedra are given by explicit
coordinates with scale `s`: octahedron `±s eᵢ`, tetrahedron at alternate cube vertices
`(s, s, s), (s, −s, −s), (−s, s, −s), (−s, −s, s)`, cube `(±s, ±s, ±s)`, and an equilateral
triangle of circumradius `|s|` in the plane `z = 0`. Hypotheses: `r⁻ > 0`, `r⁺ ≥ 0`; cation–anion
contact (`hCation`: every vertex at distance `r⁺ + r⁻` from the centre); no anion overlap
(`hNoOverlap`: distinct vertices at distance at least `2 r⁻`); anion–anion contact (`hContact`:
some pair at distance exactly `2 r⁻`).

**Version.** Purely geometric hard-sphere limits for these four ideal polyhedra. For each
polyhedron two results: under cation contact, no overlap is equivalent to `r⁺/r⁻` being at least
the limiting ratio (`*_noOverlap_iff`); with anion contact as well, `r⁺/r⁻` equals it
(`*_limiting_ratio`).

**Proof sketch.** The circumradius and shortest edge of each polyhedron, squared, are `a s²` and
`b s²` with `(a, b) = (1, 3), (3, 8), (1, 2), (3, 4)`. Contact gives `r⁺ + r⁻ = √a |s|` and
`2 r⁻ = √b |s|`, hence `r⁺/r⁻ = 2√a/√b − 1`.

**Not covered.** Prediction of actual coordination numbers (the rule's known failures), ionic
radii tables, polarization and covalency, Madelung energies and lattice stability, and
coordination polyhedra other than these four.

Direction 27 (inorganic chemistry). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Inorganic

/-- Squared Euclidean distance in three-space. -/
def sqDist (x y : Fin 3 → ℝ) : ℝ :=
  ∑ i, (x i - y i) ^ 2

/-- Vertices of an equilateral triangle of circumradius `|s|` in the plane `z = 0`. -/
noncomputable def triangleVertices (s : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![s, 0, 0], ![-s / 2, s * Real.sqrt 3 / 2, 0], ![-s / 2, -(s * Real.sqrt 3 / 2), 0]]

/-- Vertices of a regular tetrahedron at alternate vertices of the cube `(±s, ±s, ±s)`. -/
def tetrahedronVertices (s : ℝ) : Fin 4 → Fin 3 → ℝ :=
  ![![s, s, s], ![s, -s, -s], ![-s, s, -s], ![-s, -s, s]]

/-- Vertices `±s eᵢ` of a regular octahedron. -/
def octahedronVertices (s : ℝ) : Fin 6 → Fin 3 → ℝ :=
  ![![s, 0, 0], ![-s, 0, 0], ![0, s, 0], ![0, -s, 0], ![0, 0, s], ![0, 0, -s]]

/-- Vertices `(±s, ±s, ±s)` of a cube. -/
def cubeVertices (s : ℝ) : Fin 8 → Fin 3 → ℝ :=
  ![![s, s, s], ![s, s, -s], ![s, -s, s], ![s, -s, -s],
    ![-s, s, s], ![-s, s, -s], ![-s, -s, s], ![-s, -s, -s]]

/-! ### General contact algebra -/

/-! ### Distances in the four polyhedra -/

/-! ### Limiting ratios -/

/-- **Triangular coordination (CN 3), no overlap.** With all three anions touching the cation,
the anions do not overlap if and only if `r⁺/r⁻ ≥ 2/√3 − 1`. -/
theorem triangular_noOverlap_iff {s rp rm : ℝ} (hrm : 0 < rm) (hrp : 0 ≤ rp)
    (hCation : ∀ j, sqDist 0 (triangleVertices s j) = (rp + rm) ^ 2) :
    (∀ j l, j ≠ l → (2 * rm) ^ 2 ≤ sqDist (triangleVertices s j) (triangleVertices s l)) ↔
      2 / Real.sqrt 3 - 1 ≤ rp / rm := by
  sorry

/-- **Triangular limiting ratio.** With cation contact, no anion overlap and anion–anion
contact, `r⁺/r⁻ = 2/√3 − 1`. -/
theorem triangular_limiting_ratio {s rp rm : ℝ} (hrm : 0 < rm) (hrp : 0 ≤ rp)
    (hCation : ∀ j, sqDist 0 (triangleVertices s j) = (rp + rm) ^ 2)
    (hNoOverlap : ∀ j l, j ≠ l → (2 * rm) ^ 2 ≤ sqDist (triangleVertices s j) (triangleVertices s l))
    (hContact : ∃ j l, j ≠ l ∧ sqDist (triangleVertices s j) (triangleVertices s l) = (2 * rm) ^ 2) :
    rp / rm = 2 / Real.sqrt 3 - 1 := by
  sorry

/-- **Tetrahedral coordination (CN 4), no overlap.** With all four anions touching the cation,
the anions do not overlap if and only if `r⁺/r⁻ ≥ √(3/2) − 1`. -/
theorem tetrahedral_noOverlap_iff {s rp rm : ℝ} (hrm : 0 < rm) (hrp : 0 ≤ rp)
    (hCation : ∀ j, sqDist 0 (tetrahedronVertices s j) = (rp + rm) ^ 2) :
    (∀ j l, j ≠ l →
        (2 * rm) ^ 2 ≤ sqDist (tetrahedronVertices s j) (tetrahedronVertices s l)) ↔
      Real.sqrt (3 / 2) - 1 ≤ rp / rm := by
  sorry

/-- **Tetrahedral limiting ratio.** With cation contact, no anion overlap and anion–anion
contact, `r⁺/r⁻ = √(3/2) − 1`. -/
theorem tetrahedral_limiting_ratio {s rp rm : ℝ} (hrm : 0 < rm) (hrp : 0 ≤ rp)
    (hCation : ∀ j, sqDist 0 (tetrahedronVertices s j) = (rp + rm) ^ 2)
    (hNoOverlap : ∀ j l, j ≠ l →
      (2 * rm) ^ 2 ≤ sqDist (tetrahedronVertices s j) (tetrahedronVertices s l))
    (hContact : ∃ j l, j ≠ l ∧
      sqDist (tetrahedronVertices s j) (tetrahedronVertices s l) = (2 * rm) ^ 2) :
    rp / rm = Real.sqrt (3 / 2) - 1 := by
  sorry

/-- **Octahedral coordination (CN 6), no overlap.** With all six anions touching the cation,
the anions do not overlap if and only if `r⁺/r⁻ ≥ √2 − 1`. -/
theorem octahedral_noOverlap_iff {s rp rm : ℝ} (hrm : 0 < rm) (hrp : 0 ≤ rp)
    (hCation : ∀ j, sqDist 0 (octahedronVertices s j) = (rp + rm) ^ 2) :
    (∀ j l, j ≠ l →
        (2 * rm) ^ 2 ≤ sqDist (octahedronVertices s j) (octahedronVertices s l)) ↔
      Real.sqrt 2 - 1 ≤ rp / rm := by
  sorry

/-- **Octahedral limiting ratio.** With cation contact, no anion overlap and anion–anion
contact, `r⁺/r⁻ = √2 − 1`. -/
theorem octahedral_limiting_ratio {s rp rm : ℝ} (hrm : 0 < rm) (hrp : 0 ≤ rp)
    (hCation : ∀ j, sqDist 0 (octahedronVertices s j) = (rp + rm) ^ 2)
    (hNoOverlap : ∀ j l, j ≠ l →
      (2 * rm) ^ 2 ≤ sqDist (octahedronVertices s j) (octahedronVertices s l))
    (hContact : ∃ j l, j ≠ l ∧
      sqDist (octahedronVertices s j) (octahedronVertices s l) = (2 * rm) ^ 2) :
    rp / rm = Real.sqrt 2 - 1 := by
  sorry

/-- **Cubic coordination (CN 8), no overlap.** With all eight anions touching the cation,
the anions do not overlap if and only if `r⁺/r⁻ ≥ √3 − 1`. -/
theorem cubic_noOverlap_iff {s rp rm : ℝ} (hrm : 0 < rm) (hrp : 0 ≤ rp)
    (hCation : ∀ j, sqDist 0 (cubeVertices s j) = (rp + rm) ^ 2) :
    (∀ j l, j ≠ l → (2 * rm) ^ 2 ≤ sqDist (cubeVertices s j) (cubeVertices s l)) ↔
      Real.sqrt 3 - 1 ≤ rp / rm := by
  sorry

/-- **Cubic limiting ratio.** With cation contact, no anion overlap and anion–anion contact,
`r⁺/r⁻ = √3 − 1`. -/
theorem cubic_limiting_ratio {s rp rm : ℝ} (hrm : 0 < rm) (hrp : 0 ≤ rp)
    (hCation : ∀ j, sqDist 0 (cubeVertices s j) = (rp + rm) ^ 2)
    (hNoOverlap : ∀ j l, j ≠ l → (2 * rm) ^ 2 ≤ sqDist (cubeVertices s j) (cubeVertices s l))
    (hContact : ∃ j l, j ≠ l ∧ sqDist (cubeVertices s j) (cubeVertices s l) = (2 * rm) ^ 2) :
    rp / rm = Real.sqrt 3 - 1 := by
  sorry

end Coelestis.Inorganic
