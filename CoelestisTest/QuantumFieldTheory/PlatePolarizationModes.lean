import Coelestis.QuantumFieldTheory.PlatePolarizationModes

open Coelestis.QuantumFieldTheory


example : (Real.pi : ℝ) * 1 = (1 : ℤ) * Real.pi := by norm_num

example : plateLongitudinalProfile Real.pi 0 1 1 = 0 := by
  simp [plateLongitudinalProfile]
