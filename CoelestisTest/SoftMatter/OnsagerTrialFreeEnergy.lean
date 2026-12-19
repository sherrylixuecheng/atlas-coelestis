import Coelestis.SoftMatter.OnsagerTrialFreeEnergy

set_option autoImplicit false

open Coelestis.SoftMatter

example :
    (∫ x in (-1 : ℝ)..1, onsagerQuadrupoleTrial x * Real.log (onsagerQuadrupoleTrial x) / 2) +
      16 / 2 * onsagerQuadrupolePairVolume 1 1 < 16 / 2 * (Real.pi * 1 ^ 2 * 1 / 2) :=
  onsager_trial_free_energy_lt 16 1 1 (by nlinarith [Real.pi_gt_three])
