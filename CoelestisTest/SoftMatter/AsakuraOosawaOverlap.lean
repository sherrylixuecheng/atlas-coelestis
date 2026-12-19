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

end Coelestis.SoftMatter
