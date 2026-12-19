import Coelestis.VibrationRotation.MorseGroundMode

open Coelestis.VibrationRotation

example : morsePotential 1 0 = 0 := by norm_num [morsePotential]

example : 0 < morseGroundMode 1 0 ∧
    -(deriv (deriv (morseGroundMode 1)) 0) = (3 / 4) * morseGroundMode 1 0 := by
  have h := (morse_ground_mode_equation (depth := 1) (by norm_num)).2 0
  norm_num [morsePotential] at h
  exact h
