import Coelestis.AdvancedQuantum.LandauTorusFluxMultiplicity

open Coelestis.AdvancedQuantum


example : Module.finrank ℂ (landauTorusCoefficients 3) = 3 :=
  landau_torus_flux_multiplicity 3
