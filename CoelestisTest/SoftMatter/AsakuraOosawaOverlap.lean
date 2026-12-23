import Coelestis.SoftMatter.AsakuraOosawaOverlap

/-! Concrete checks for the asakura–oosawa depletion potential model. -/

set_option autoImplicit false

namespace Coelestis.SoftMatter

example : -(2 : ℝ) * (12 - (4 + 4 - 1)) - (-2 * (12 - 4 - 4)) = -2 := by
  simpa using (depletion_overlap_work 2 12 4 4 1 (by norm_num) (by norm_num)).1

example : - (2 : ℝ) * max (2 * 1 - 3) 0 = 0 :=
  (depletion_plates 2 1 3 (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)

example : -(1 : ℝ) * (2 * ∫ z in ((2:ℝ)/2)..1, Real.pi * (1^2 - z^2)) = 0 := by
  have h := (depletion_spheres 1 1 2 (by norm_num) (by norm_num) (by norm_num)).1
  rw [h]
  norm_num

/-- The attractive plate case `h = 1 < 2δ = 2`: the work `−2 · max(1, 0) = −2` is negative. -/
example : -(2 : ℝ) * max (2 * 1 - 1) 0 < 0 :=
  (depletion_plates 2 1 1 (by norm_num) (by norm_num) (by norm_num)).1.2 (by norm_num)

/-- The attractive sphere case `d = R = 1`: the lens work is `−π · 5 · 1 / 12` and negative. -/
example : -(1 : ℝ) * (2 * ∫ z in ((1 : ℝ) / 2)..1, Real.pi * (1 ^ 2 - z ^ 2)) =
      -1 * Real.pi * (4 * 1 + 1) * (2 * 1 - 1) ^ 2 / 12 ∧
    -(1 : ℝ) * (2 * ∫ z in ((1 : ℝ) / 2)..1, Real.pi * (1 ^ 2 - z ^ 2)) < 0 := by
  have h := depletion_spheres 1 1 1 (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h.1, h.2.2 (by norm_num)⟩

end Coelestis.SoftMatter
