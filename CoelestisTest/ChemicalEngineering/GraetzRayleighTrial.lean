import Coelestis.ChemicalEngineering.GraetzRayleighTrial

set_option autoImplicit false

open Coelestis.ChemicalEngineering

open Coelestis.ChemicalEngineering

example : (∫ r in (0 : ℝ)..1, graetzRadialWeight r * (1 - r ^ 2) ^ 2) = 1 / 8 :=
  graetz_polynomial_trial_integrals.2
