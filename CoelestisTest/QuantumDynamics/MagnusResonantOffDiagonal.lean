import Coelestis.QuantumDynamics.MagnusResonantOffDiagonal

set_option autoImplicit false

open Coelestis.QuantumDynamics

example : ¬ ∃ b : ℂ, b * magnusRelativePhaseIntegral Real.pi = 1 :=
  magnus_resonant_entry_obstruction 1 one_ne_zero
