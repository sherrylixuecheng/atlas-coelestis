import Coelestis.Astrophysics.BondiPolytropic

open Coelestis.Astrophysics

-- At the reference density, the constitutive relation recovers the far-field sound speed.
example : bondiSoundSq (3/2) 2 1 1 = 4 := by
  norm_num [bondiSoundSq]

-- A stationary, uniform zero-gravity background realizes the wind hypotheses.
example : (1 : ℝ) ^ 2 * (0 ^ 2 - bondiSoundSq (3/2) 1 1 1) * 0 =
    0 * (2 * bondiSoundSq (3/2) 1 1 1 * 1 - 0 * 0) := by
  exact bondi_polytropic_wind
    (G := 0) (M := 0) (γ := 3/2) (c := 1) (ρinf := 1) (Mdot := 0)
    (ρ := fun _ => 1) (v := fun _ => 0) (r := 1)
    (by norm_num) (by norm_num)
    (by intro x hx; norm_num)
    (by intro x hx; norm_num [bondiSoundSq]) (by norm_num) (by norm_num)
    (hasDerivAt_const 1 1) (hasDerivAt_const 1 0)
