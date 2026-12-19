import Coelestis.GeneralRelativity.SphericalADMFlux

open Coelestis.GeneralRelativity


example : (2 : ℝ) ^ 3 * ((1 / (1 / 2 : ℝ) - 1) / 2 ^ 2) / 2 =
    arealHawkingMass (fun _ => 1 / 2) 2 / (1 / 2 : ℝ) := by
  norm_num [arealHawkingMass]
