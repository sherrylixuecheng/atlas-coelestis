import Coelestis.QuantumFieldTheory.CasimirRenormalizedPressure

open Coelestis.QuantumFieldTheory

example : -deriv (plateInteractionPerArea 1 1) 1 = -Real.pi^2 / 240 := by
  simpa using (plate_electromagnetic_pressure 1 1 1 zero_lt_one zero_lt_one zero_lt_one).1

example : plateInteractionPerArea 1 1 2 = plateInteractionPerArea 1 1 1 / 8 := by
  rw [(plate_interaction_per_area 1 1 2 (by norm_num)).1,
    (plate_interaction_per_area 1 1 1 zero_lt_one).1]
  ring
