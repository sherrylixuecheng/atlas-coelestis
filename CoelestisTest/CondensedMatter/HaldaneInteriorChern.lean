import Coelestis.CondensedMatter.HaldaneInteriorChern

set_option autoImplicit false
open Coelestis.CondensedMatter

/-- Non-vacuity: `m = 0, c = 1` lies in the opposite-mass region. -/
example : (0 : ℝ) ^ 2 < 27 * 1 ^ 2 := by norm_num

/-- Known answer: at `m = 0, c = 1` the Chern number is `+1`. -/
example :
    (1 / (2 * Real.pi)) *
      (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
        haldaneTextureCurvature
          (fun k => haldaneAngleX k / haldaneAngleRadius 0 1 k)
          (fun k => haldaneAngleY k / haldaneAngleRadius 0 1 k)
          (fun k => haldaneAngleZ 0 1 k / haldaneAngleRadius 0 1 k) (x, y)) = 1 := by
  rw [haldane_chern_eq_valley_index 0 1 (by norm_num)]
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h1 : (0 : ℝ) < 0 + 3 * Real.sqrt 3 * 1 := by positivity
  have h2 : ¬ (0 : ℝ) < 0 - 3 * Real.sqrt 3 * 1 := by linarith
  simp [haldaneNorthValleyIndex, h1, h2]

/-- Known answer: reversing `c` reverses the flux, `-2π` at `m = 1, c = -1`. -/
example :
    (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
      haldaneTextureCurvature
        (fun k => haldaneAngleX k / haldaneAngleRadius 1 (-1) k)
        (fun k => haldaneAngleY k / haldaneAngleRadius 1 (-1) k)
        (fun k => haldaneAngleZ 1 (-1) k / haldaneAngleRadius 1 (-1) k) (x, y)) =
      -(2 * Real.pi) := by
  rw [haldane_interior_berry_flux 1 (-1) (by norm_num)]
  norm_num
