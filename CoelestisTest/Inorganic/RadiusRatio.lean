import Coelestis.Inorganic.RadiusRatio

/-!
# Tests for the radius-ratio rule

1. **Known answers**: squared circumradius and edge of the unit polyhedra, `1` and `2` for the
   octahedron, `3` and `8` for the tetrahedron, `3` and `4` for the cube.
2. **Non-vacuity, octahedral**: `r⁻ = 1`, `r⁺ = √2 − 1`, `s = √2` satisfy every hypothesis of
   `octahedral_limiting_ratio`.
3. **Non-vacuity, cubic**: `r⁻ = 1`, `r⁺ = √3 − 1`, `s = 1` satisfy every hypothesis of
   `cubic_limiting_ratio`.
4. **The rule**: with octahedral cation contact at `s = 2`, `r⁻ = 1`, `r⁺ = 1`, the anions do not
   overlap, since `1 ≥ √2 − 1`.
-/

namespace Coelestis.Inorganic.RadiusRatioTest

open Coelestis.Inorganic

/-- Test 1. -/
example : sqDist 0 (octahedronVertices 1 0) = 1 ∧
    sqDist (octahedronVertices 1 0) (octahedronVertices 1 2) = 2 ∧
    sqDist 0 (tetrahedronVertices 1 0) = 3 ∧
    sqDist (tetrahedronVertices 1 0) (tetrahedronVertices 1 1) = 8 ∧
    sqDist 0 (cubeVertices 1 0) = 3 ∧ sqDist (cubeVertices 1 0) (cubeVertices 1 1) = 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [sqDist, octahedronVertices, tetrahedronVertices, cubeVertices, Fin.sum_univ_three] <;>
    norm_num

/-- Test 2. -/
example : (Real.sqrt 2 - 1) / 1 = Real.sqrt 2 - 1 := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs : 1 ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  apply octahedral_limiting_ratio (s := Real.sqrt 2) one_pos (by linarith)
  · intro j
    fin_cases j <;> simp [sqDist, octahedronVertices, Fin.sum_univ_three]
  · intro j l hjl
    fin_cases j <;> fin_cases l <;>
      simp_all [sqDist, octahedronVertices, Fin.sum_univ_three] <;> nlinarith
  · exact ⟨0, 2, by decide, by simp [sqDist, octahedronVertices, Fin.sum_univ_three]; nlinarith⟩

/-- Test 3. -/
example : (Real.sqrt 3 - 1) / 1 = Real.sqrt 3 - 1 := by
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hs : 1 ≤ Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  apply cubic_limiting_ratio (s := 1) one_pos (by linarith)
  · intro j
    fin_cases j <;> simp [sqDist, cubeVertices, Fin.sum_univ_three] <;> nlinarith
  · intro j l hjl
    fin_cases j <;> fin_cases l <;> simp_all [sqDist, cubeVertices, Fin.sum_univ_three] <;>
      norm_num
  · exact ⟨0, 1, by decide, by simp [sqDist, cubeVertices, Fin.sum_univ_three]; norm_num⟩

/-- Test 4. -/
example : ∀ j l : Fin 6, j ≠ l →
    (2 * (1 : ℝ)) ^ 2 ≤ sqDist (octahedronVertices 2 j) (octahedronVertices 2 l) := by
  have hCation : ∀ j, sqDist 0 (octahedronVertices 2 j) = ((1 : ℝ) + 1) ^ 2 := by
    intro j
    fin_cases j <;> simp [sqDist, octahedronVertices, Fin.sum_univ_three] <;> norm_num
  refine (octahedral_noOverlap_iff one_pos zero_le_one hCation).2 ?_
  have : Real.sqrt 2 ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  norm_num
  linarith

end Coelestis.Inorganic.RadiusRatioTest
