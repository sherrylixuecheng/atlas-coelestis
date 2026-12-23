import Coelestis.Electromagnetism.Fermat

/-!
# Tests for EL-01 · Fermat's principle of least time implies Snell's law

1. **The hypotheses can hold together** (the statements are not vacuous): `n₁ = n₂ = c = 1`,
   `a = b = 1`, `d = 2` satisfy all positivity assumptions.
2. **Known answer, no refraction**: with equal indices, `a = 1`, `b = 2`, `d = 3`, the least-time
   path is the straight line from `(0, 1)` to `(3, −2)`, which crosses `y = 0` at `x = 1` (not at the
   midpoint); there `sin θ₁ = sin θ₂ = 1/√2` and `T(1) = 3√2`.
3. **Known answer, refraction**: `n₁ = 1`, `n₂ = 6/5`, `a = 4`, `b = √3`, `d = 4`. At `x = 3` the
   segments are a 3-4-5 triangle (`sin θ₁ = 3/5`) and a 1-√3-2 triangle (`sin θ₂ = 1/2`), and
   `1 · 3/5 = 6/5 · 1/2`, so `x = 3` is the unique least-time crossing point, and it lies in `(0, 4)`.
-/

namespace Coelestis.Electromagnetism.Test

open Set

/-- Test 1: the hypotheses can hold together, and then a least-time path exists. -/
example : ∃ n₁ n₂ c a b d : ℝ, 0 < n₁ ∧ 0 < n₂ ∧ 0 < c ∧ 0 < a ∧ 0 < b ∧ 0 < d ∧
    ∃! x, x ∈ Icc 0 d ∧ IsMinOn (opticalTime n₁ n₂ c a b d) (Icc 0 d) x :=
  ⟨1, 1, 1, 1, 1, 2, one_pos, one_pos, one_pos, one_pos, one_pos, two_pos,
    existsUnique_isMinOn_Icc one_pos one_pos one_pos one_pos one_pos two_pos⟩

/-- Test 2a: `T(1) = 3√2` for `n₁ = n₂ = c = 1`, `a = 1`, `b = 2`, `d = 3`. -/
example : opticalTime 1 1 1 1 2 3 1 = 3 * √2 := by
  have h8 : √8 = 2 * √2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  unfold opticalTime; norm_num [h8]; ring

/-- Test 2b: the straight line through `x = 1` satisfies Snell's law with equal indices. -/
private theorem straight_snell : (1 : ℝ) * sinAngle 1 1 = 1 * sinAngle 2 (3 - 1) := by
  have h8 : √8 = 2 * √2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have : (0 : ℝ) < √2 := by positivity
  unfold sinAngle; norm_num [h8]; field_simp

/-- Test 2c: so `x = 1` minimizes the travel time over `[0, 3]`. -/
example : IsMinOn (opticalTime 1 1 1 1 2 3) (Icc 0 3) 1 :=
  (isMinOn_Icc_iff_snell one_pos one_pos one_pos one_pos two_pos (by norm_num)
    ⟨zero_le_one, by norm_num⟩).2 straight_snell

/-- Test 3a: `n₁ sin θ₁ = n₂ sin θ₂` at `x = 3` for `n₁ = 1`, `n₂ = 6/5`, `a = 4`, `b = √3`, `d = 4`. -/
private theorem refraction_snell : (1 : ℝ) * sinAngle 4 3 = 6 / 5 * sinAngle (√3) (4 - 3) := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h25 : √(25 : ℝ) = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold sinAngle; rw [h3]; norm_num [h25, h4]

/-- Test 3b: hence `x = 3` is the least-time crossing point on `[0, 4]` ... -/
private theorem refraction_min : IsMinOn (opticalTime 1 (6 / 5) 1 4 (√3) 4) (Icc 0 4) 3 :=
  (isMinOn_Icc_iff_snell one_pos (by norm_num) one_pos (by norm_num)
    (Real.sqrt_pos.2 (by norm_num)) (by norm_num) ⟨by norm_num, by norm_num⟩).2 refraction_snell

/-- Test 3c: ... it lies strictly inside `(0, 4)` ... -/
example : (3 : ℝ) ∈ Ioo 0 4 :=
  mem_Ioo_of_isMinOn_Icc one_pos (by norm_num) one_pos (by norm_num)
    (Real.sqrt_pos.2 (by norm_num)) (by norm_num) ⟨by norm_num, by norm_num⟩ refraction_min

/-- Test 3d: ... and it is also the minimizer over the whole line, and the only one. -/
example : ∀ y, IsMinOn (opticalTime 1 (6 / 5) 1 4 (√3) 4) univ y ↔ y = 3 := by
  have hpos : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have h3 : IsMinOn (opticalTime 1 (6 / 5) 1 4 (√3) 4) univ 3 :=
    (isMinOn_univ_iff_isMinOn_Icc one_pos (by norm_num) one_pos (by norm_num) hpos (by norm_num)
      3).2 ⟨⟨by norm_num, by norm_num⟩, refraction_min⟩
  intro y
  obtain ⟨z, -, hz⟩ : ∃! x, IsMinOn (opticalTime 1 (6 / 5) 1 4 (√3) 4) univ x :=
    existsUnique_isMinOn_univ one_pos (by norm_num) one_pos (by norm_num) hpos (by norm_num)
  exact ⟨fun hy => (hz y hy).trans (hz 3 h3).symm, fun hy => hy ▸ h3⟩

/-- Test 4: strict convexity is usable: the travel time is strictly convex on `[0, d]`. -/
example : StrictConvexOn ℝ (Icc 0 3) (opticalTime 1 1 1 1 2 3) :=
  (opticalTime_strictConvexOn one_pos one_pos one_pos one_pos two_pos).subset (subset_univ _)
    (convex_Icc 0 3)

end Coelestis.Electromagnetism.Test
