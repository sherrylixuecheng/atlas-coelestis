import Coelestis.SoftMatter.TubeSurvivalMode

/-! # PS-11 · Absorbing tube walk with three and four sites -/

set_option autoImplicit false

open Coelestis.SoftMatter

example :
    Real.cos (Real.pi / 2) * Real.sin (Real.pi / 2) ≤ tubeSurvival 2 1 1 ∧
      Real.sin (Real.pi / 2) * tubeSurvival 2 1 1 ≤ Real.cos (Real.pi / 2) * Real.sin (Real.pi / 2) := by
  simpa using tube_survival_first_mode_bounds 2 (by decide) 1 1 (by decide)

example : tubeSurvival 3 2 1 = 1 / 4 := by norm_num [tubeSurvival]

example : tubeSurvival 2 1 1 = 0 := by norm_num [tubeSurvival]
