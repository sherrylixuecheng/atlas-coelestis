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

private lemma ratio_of_contact {a b s rp rm : ℝ} (hrm : 0 < rm) (hrp : 0 ≤ rp) (ha : 0 < a)
    (hb : 0 < b) (hC : (rp + rm) ^ 2 = a * s ^ 2) (hA : (2 * rm) ^ 2 = b * s ^ 2) :
    rp / rm = 2 * Real.sqrt a / Real.sqrt b - 1 := by
  have hx : rp + rm = Real.sqrt a * |s| := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ rp + rm), hC, Real.sqrt_mul ha.le, Real.sqrt_sq_eq_abs]
  have hy : 2 * rm = Real.sqrt b * |s| := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * rm), hA, Real.sqrt_mul hb.le, Real.sqrt_sq_eq_abs]
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have hs : 0 < |s| := by
    by_contra h
    have : |s| = 0 := le_antisymm (not_lt.1 h) (abs_nonneg s)
    rw [this, mul_zero] at hy
    linarith
  rw [div_eq_iff hrm.ne', sub_mul, div_mul_eq_mul_div, eq_sub_iff_add_eq,
    eq_div_iff hsb.ne']
  have : rp * Real.sqrt b * |s| + rm * Real.sqrt b * |s| = 2 * Real.sqrt a * rm * |s| := by
    have h1 : (rp + rm) * (Real.sqrt b * |s|) = Real.sqrt a * |s| * (2 * rm) := by
      rw [hx, hy]
    linarith
  have h2 := mul_right_cancel₀ hs.ne' (show (rp * Real.sqrt b + rm * Real.sqrt b) * |s| =
    (2 * Real.sqrt a * rm) * |s| by linarith)
  linarith

private lemma noOverlap_iff_of_contact {a b s rp rm : ℝ} (hrm : 0 < rm) (hrp : 0 ≤ rp)
    (ha : 0 < a) (hb : 0 < b) (hC : (rp + rm) ^ 2 = a * s ^ 2) :
    (2 * rm) ^ 2 ≤ b * s ^ 2 ↔ 2 * Real.sqrt a / Real.sqrt b - 1 ≤ rp / rm := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have hs2 : s ^ 2 = (rp + rm) ^ 2 / a := by rw [hC]; field_simp
  rw [hs2, sub_le_iff_le_add, div_add_one hrm.ne', div_le_div_iff₀ hsb hrm]
  have hsqa := Real.sq_sqrt ha.le
  have hsqb := Real.sq_sqrt hb.le
  constructor
  · intro h
    have h' : (2 * Real.sqrt a * rm) ^ 2 ≤ ((rp + rm) * Real.sqrt b) ^ 2 := by
      have : (2 * rm) ^ 2 * a ≤ b * (rp + rm) ^ 2 := by
        rw [← mul_div_assoc, le_div_iff₀ ha] at h
        exact h
      nlinarith [this]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h'
  · intro h
    have h' := pow_le_pow_left₀ (by positivity) h 2
    rw [← mul_div_assoc, le_div_iff₀ ha]
    nlinarith [h']

/-! ### Distances in the four polyhedra -/

private lemma triangle_center (s : ℝ) (j : Fin 3) :
    sqDist 0 (triangleVertices s j) = 1 * s ^ 2 := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  fin_cases j <;> simp [sqDist, triangleVertices, Fin.sum_univ_three] <;> nlinarith [h3]

private lemma triangle_edge (s : ℝ) (j l : Fin 3) (hjl : j ≠ l) :
    sqDist (triangleVertices s j) (triangleVertices s l) = 3 * s ^ 2 := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  fin_cases j <;> fin_cases l <;> simp [sqDist, triangleVertices, Fin.sum_univ_three] at hjl ⊢ <;>
    nlinarith [h3]

private lemma tetrahedron_center (s : ℝ) (j : Fin 4) :
    sqDist 0 (tetrahedronVertices s j) = 3 * s ^ 2 := by
  fin_cases j <;> simp [sqDist, tetrahedronVertices, Fin.sum_univ_three] <;> ring

private lemma tetrahedron_edge (s : ℝ) (j l : Fin 4) (hjl : j ≠ l) :
    sqDist (tetrahedronVertices s j) (tetrahedronVertices s l) = 8 * s ^ 2 := by
  fin_cases j <;> fin_cases l <;> simp_all [sqDist, tetrahedronVertices, Fin.sum_univ_three] <;>
    ring

private lemma octahedron_center (s : ℝ) (j : Fin 6) :
    sqDist 0 (octahedronVertices s j) = 1 * s ^ 2 := by
  fin_cases j <;> simp [sqDist, octahedronVertices, Fin.sum_univ_three]

private lemma octahedron_edge_le (s : ℝ) (j l : Fin 6) (hjl : j ≠ l) :
    2 * s ^ 2 ≤ sqDist (octahedronVertices s j) (octahedronVertices s l) := by
  fin_cases j <;> fin_cases l <;> simp_all [sqDist, octahedronVertices, Fin.sum_univ_three] <;>
    nlinarith [sq_nonneg s]

private lemma octahedron_edge_eq (s : ℝ) :
    sqDist (octahedronVertices s 0) (octahedronVertices s 2) = 2 * s ^ 2 := by
  simp [sqDist, octahedronVertices, Fin.sum_univ_three]; ring

private lemma cube_center (s : ℝ) (j : Fin 8) :
    sqDist 0 (cubeVertices s j) = 3 * s ^ 2 := by
  fin_cases j <;> simp [sqDist, cubeVertices, Fin.sum_univ_three] <;> ring

private lemma cube_edge_le (s : ℝ) (j l : Fin 8) (hjl : j ≠ l) :
    4 * s ^ 2 ≤ sqDist (cubeVertices s j) (cubeVertices s l) := by
  fin_cases j <;> fin_cases l <;> simp_all [sqDist, cubeVertices, Fin.sum_univ_three] <;>
    nlinarith [sq_nonneg s]

private lemma cube_edge_eq (s : ℝ) :
    sqDist (cubeVertices s 0) (cubeVertices s 1) = 4 * s ^ 2 := by
  simp [sqDist, cubeVertices, Fin.sum_univ_three]; ring

/-- Shortest-edge characterization shared by the four polyhedra. -/
private lemma min_edge_of {n : ℕ} {V : Fin n → Fin 3 → ℝ} {b s rm : ℝ}
    (hle : ∀ j l, j ≠ l → b * s ^ 2 ≤ sqDist (V j) (V l))
    (hContact : ∃ j l, j ≠ l ∧ sqDist (V j) (V l) = (2 * rm) ^ 2)
    (hNoOverlap : ∀ j l, j ≠ l → (2 * rm) ^ 2 ≤ sqDist (V j) (V l))
    {j₀ l₀ : Fin n} (h₀ : j₀ ≠ l₀) (heq : sqDist (V j₀) (V l₀) = b * s ^ 2) :
    (2 * rm) ^ 2 = b * s ^ 2 := by
  obtain ⟨j, l, hjl, hd⟩ := hContact
  have h1 := hle j l hjl
  have h2 := hNoOverlap j₀ l₀ h₀
  linarith

private lemma noOverlap_iff_min {n : ℕ} {V : Fin n → Fin 3 → ℝ} {b s rm : ℝ}
    (hle : ∀ j l, j ≠ l → b * s ^ 2 ≤ sqDist (V j) (V l))
    {j₀ l₀ : Fin n} (h₀ : j₀ ≠ l₀) (heq : sqDist (V j₀) (V l₀) = b * s ^ 2) :
    (∀ j l, j ≠ l → (2 * rm) ^ 2 ≤ sqDist (V j) (V l)) ↔ (2 * rm) ^ 2 ≤ b * s ^ 2 := by
  constructor
  · intro h
    exact heq ▸ h j₀ l₀ h₀
  · intro h j l hjl
    exact h.trans (hle j l hjl)

/-! ### Limiting ratios -/

/-- **Triangular coordination (CN 3), no overlap.** With all three anions touching the cation,
the anions do not overlap if and only if `r⁺/r⁻ ≥ 2/√3 − 1`. -/
theorem triangular_noOverlap_iff {s rp rm : ℝ} (hrm : 0 < rm) (hrp : 0 ≤ rp)
    (hCation : ∀ j, sqDist 0 (triangleVertices s j) = (rp + rm) ^ 2) :
    (∀ j l, j ≠ l → (2 * rm) ^ 2 ≤ sqDist (triangleVertices s j) (triangleVertices s l)) ↔
      2 / Real.sqrt 3 - 1 ≤ rp / rm := by
  have hle : ∀ j l, j ≠ l → 3 * s ^ 2 ≤ sqDist (triangleVertices s j) (triangleVertices s l) :=
    fun j l h => (triangle_edge s j l h).ge
  rw [noOverlap_iff_min hle (show (0 : Fin 3) ≠ 1 by decide) (triangle_edge s 0 1 (by decide))]
  have hC : (rp + rm) ^ 2 = 1 * s ^ 2 := (hCation 0).symm.trans (triangle_center s 0)
  rw [noOverlap_iff_of_contact hrm hrp one_pos (by norm_num) hC, Real.sqrt_one, mul_one]

/-- **Triangular limiting ratio.** With cation contact, no anion overlap and anion–anion
contact, `r⁺/r⁻ = 2/√3 − 1`. -/
theorem triangular_limiting_ratio {s rp rm : ℝ} (hrm : 0 < rm) (hrp : 0 ≤ rp)
    (hCation : ∀ j, sqDist 0 (triangleVertices s j) = (rp + rm) ^ 2)
    (hNoOverlap : ∀ j l, j ≠ l → (2 * rm) ^ 2 ≤ sqDist (triangleVertices s j) (triangleVertices s l))
    (hContact : ∃ j l, j ≠ l ∧ sqDist (triangleVertices s j) (triangleVertices s l) = (2 * rm) ^ 2) :
    rp / rm = 2 / Real.sqrt 3 - 1 := by
  have hle : ∀ j l, j ≠ l → 3 * s ^ 2 ≤ sqDist (triangleVertices s j) (triangleVertices s l) :=
    fun j l h => (triangle_edge s j l h).ge
  have hA := min_edge_of hle hContact hNoOverlap (show (0 : Fin 3) ≠ 1 by decide)
    (triangle_edge s 0 1 (by decide))
  have hC : (rp + rm) ^ 2 = 1 * s ^ 2 := (hCation 0).symm.trans (triangle_center s 0)
  rw [ratio_of_contact hrm hrp one_pos (by norm_num) hC hA, Real.sqrt_one, mul_one]

/-- **Tetrahedral coordination (CN 4), no overlap.** With all four anions touching the cation,
the anions do not overlap if and only if `r⁺/r⁻ ≥ √(3/2) − 1`. -/
theorem tetrahedral_noOverlap_iff {s rp rm : ℝ} (hrm : 0 < rm) (hrp : 0 ≤ rp)
    (hCation : ∀ j, sqDist 0 (tetrahedronVertices s j) = (rp + rm) ^ 2) :
    (∀ j l, j ≠ l →
        (2 * rm) ^ 2 ≤ sqDist (tetrahedronVertices s j) (tetrahedronVertices s l)) ↔
      Real.sqrt (3 / 2) - 1 ≤ rp / rm := by
  have hle : ∀ j l, j ≠ l →
      8 * s ^ 2 ≤ sqDist (tetrahedronVertices s j) (tetrahedronVertices s l) :=
    fun j l h => (tetrahedron_edge s j l h).ge
  rw [noOverlap_iff_min hle (show (0 : Fin 4) ≠ 1 by decide) (tetrahedron_edge s 0 1 (by decide))]
  have hC : (rp + rm) ^ 2 = 3 * s ^ 2 := (hCation 0).symm.trans (tetrahedron_center s 0)
  rw [noOverlap_iff_of_contact hrm hrp (by norm_num) (by norm_num) hC]
  have : 2 * Real.sqrt 3 / Real.sqrt 8 = Real.sqrt (3 / 2) := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num), Real.sqrt_div' 3 (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
  rw [this]

/-- **Tetrahedral limiting ratio.** With cation contact, no anion overlap and anion–anion
contact, `r⁺/r⁻ = √(3/2) − 1`. -/
theorem tetrahedral_limiting_ratio {s rp rm : ℝ} (hrm : 0 < rm) (hrp : 0 ≤ rp)
    (hCation : ∀ j, sqDist 0 (tetrahedronVertices s j) = (rp + rm) ^ 2)
    (hNoOverlap : ∀ j l, j ≠ l →
      (2 * rm) ^ 2 ≤ sqDist (tetrahedronVertices s j) (tetrahedronVertices s l))
    (hContact : ∃ j l, j ≠ l ∧
      sqDist (tetrahedronVertices s j) (tetrahedronVertices s l) = (2 * rm) ^ 2) :
    rp / rm = Real.sqrt (3 / 2) - 1 := by
  have hle : ∀ j l, j ≠ l →
      8 * s ^ 2 ≤ sqDist (tetrahedronVertices s j) (tetrahedronVertices s l) :=
    fun j l h => (tetrahedron_edge s j l h).ge
  have hA := min_edge_of hle hContact hNoOverlap (show (0 : Fin 4) ≠ 1 by decide)
    (tetrahedron_edge s 0 1 (by decide))
  have hC : (rp + rm) ^ 2 = 3 * s ^ 2 := (hCation 0).symm.trans (tetrahedron_center s 0)
  rw [ratio_of_contact hrm hrp (by norm_num) (by norm_num) hC hA]
  rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num), Real.sqrt_div' 3 (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp

/-- **Octahedral coordination (CN 6), no overlap.** With all six anions touching the cation,
the anions do not overlap if and only if `r⁺/r⁻ ≥ √2 − 1`. -/
theorem octahedral_noOverlap_iff {s rp rm : ℝ} (hrm : 0 < rm) (hrp : 0 ≤ rp)
    (hCation : ∀ j, sqDist 0 (octahedronVertices s j) = (rp + rm) ^ 2) :
    (∀ j l, j ≠ l →
        (2 * rm) ^ 2 ≤ sqDist (octahedronVertices s j) (octahedronVertices s l)) ↔
      Real.sqrt 2 - 1 ≤ rp / rm := by
  rw [noOverlap_iff_min (octahedron_edge_le s) (show (0 : Fin 6) ≠ 2 by decide)
    (octahedron_edge_eq s)]
  have hC : (rp + rm) ^ 2 = 1 * s ^ 2 := (hCation 0).symm.trans (octahedron_center s 0)
  rw [noOverlap_iff_of_contact hrm hrp one_pos (by norm_num) hC, Real.sqrt_one, mul_one]
  have h2 : 2 / Real.sqrt 2 = Real.sqrt 2 := by
    rw [div_eq_iff (by positivity), Real.mul_self_sqrt (by norm_num)]
  rw [h2]

/-- **Octahedral limiting ratio.** With cation contact, no anion overlap and anion–anion
contact, `r⁺/r⁻ = √2 − 1`. -/
theorem octahedral_limiting_ratio {s rp rm : ℝ} (hrm : 0 < rm) (hrp : 0 ≤ rp)
    (hCation : ∀ j, sqDist 0 (octahedronVertices s j) = (rp + rm) ^ 2)
    (hNoOverlap : ∀ j l, j ≠ l →
      (2 * rm) ^ 2 ≤ sqDist (octahedronVertices s j) (octahedronVertices s l))
    (hContact : ∃ j l, j ≠ l ∧
      sqDist (octahedronVertices s j) (octahedronVertices s l) = (2 * rm) ^ 2) :
    rp / rm = Real.sqrt 2 - 1 := by
  have hA := min_edge_of (octahedron_edge_le s) hContact hNoOverlap
    (show (0 : Fin 6) ≠ 2 by decide) (octahedron_edge_eq s)
  have hC : (rp + rm) ^ 2 = 1 * s ^ 2 := (hCation 0).symm.trans (octahedron_center s 0)
  rw [ratio_of_contact hrm hrp one_pos (by norm_num) hC hA, Real.sqrt_one, mul_one]
  rw [div_eq_iff (by positivity) |>.2 (Real.mul_self_sqrt (by norm_num)).symm]

/-- **Cubic coordination (CN 8), no overlap.** With all eight anions touching the cation,
the anions do not overlap if and only if `r⁺/r⁻ ≥ √3 − 1`. -/
theorem cubic_noOverlap_iff {s rp rm : ℝ} (hrm : 0 < rm) (hrp : 0 ≤ rp)
    (hCation : ∀ j, sqDist 0 (cubeVertices s j) = (rp + rm) ^ 2) :
    (∀ j l, j ≠ l → (2 * rm) ^ 2 ≤ sqDist (cubeVertices s j) (cubeVertices s l)) ↔
      Real.sqrt 3 - 1 ≤ rp / rm := by
  rw [noOverlap_iff_min (cube_edge_le s) (show (0 : Fin 8) ≠ 1 by decide) (cube_edge_eq s)]
  have hC : (rp + rm) ^ 2 = 3 * s ^ 2 := (hCation 0).symm.trans (cube_center s 0)
  rw [noOverlap_iff_of_contact hrm hrp (by norm_num) (by norm_num) hC]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4, mul_div_cancel_left₀ _ two_ne_zero]

/-- **Cubic limiting ratio.** With cation contact, no anion overlap and anion–anion contact,
`r⁺/r⁻ = √3 − 1`. -/
theorem cubic_limiting_ratio {s rp rm : ℝ} (hrm : 0 < rm) (hrp : 0 ≤ rp)
    (hCation : ∀ j, sqDist 0 (cubeVertices s j) = (rp + rm) ^ 2)
    (hNoOverlap : ∀ j l, j ≠ l → (2 * rm) ^ 2 ≤ sqDist (cubeVertices s j) (cubeVertices s l))
    (hContact : ∃ j l, j ≠ l ∧ sqDist (cubeVertices s j) (cubeVertices s l) = (2 * rm) ^ 2) :
    rp / rm = Real.sqrt 3 - 1 := by
  have hA := min_edge_of (cube_edge_le s) hContact hNoOverlap (show (0 : Fin 8) ≠ 1 by decide)
    (cube_edge_eq s)
  have hC : (rp + rm) ^ 2 = 3 * s ^ 2 := (hCation 0).symm.trans (cube_center s 0)
  rw [ratio_of_contact hrm hrp (by norm_num) (by norm_num) hC hA]
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4, mul_div_cancel_left₀ _ two_ne_zero]

end Coelestis.Inorganic
