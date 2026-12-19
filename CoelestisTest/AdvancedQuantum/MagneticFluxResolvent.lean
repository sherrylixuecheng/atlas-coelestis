import Coelestis.AdvancedQuantum.MagneticFluxResolvent

open Coelestis.AdvancedQuantum


example : abRingEnergy (1 / 2) 0 = 1 / 4 := by
  norm_num [abRingEnergy]

example : (0 : ℂ) ∈ Set.range (abRingEnergy 1) := by
  exact ⟨1, by norm_num [abRingEnergy]⟩
