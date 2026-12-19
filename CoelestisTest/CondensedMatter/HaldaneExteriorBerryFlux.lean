import Coelestis.CondensedMatter.HaldaneExteriorBerryFlux

set_option autoImplicit false
open Coelestis.CondensedMatter

example (k : ℝ × ℝ) :
    haldaneTextureCurvature (fun _ => 0) (fun _ => 0) (fun _ => 1) k = 0 := by
  simp [haldaneTextureCurvature, haldanePartial, haldane_occupied_curvature_formula]

example :
    (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
      haldaneTextureCurvature
        (fun k => haldaneAngleX k / haldaneAngleRadius 1 0 k)
        (fun k => haldaneAngleY k / haldaneAngleRadius 1 0 k)
        (fun k => haldaneAngleZ 1 0 k / haldaneAngleRadius 1 0 k) (x,y)) = 0 :=
  haldane_exterior_zero_berry_flux 1 0 (by norm_num)
