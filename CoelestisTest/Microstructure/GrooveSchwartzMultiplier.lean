import Coelestis.Microstructure.GrooveSchwartzMultiplier

open Coelestis.Microstructure

example (a : ℝ) : grooveWeight a 0 = 1 := by simp [grooveWeight]

example (x : ℝ) : grooveWeight 1 (-x) = grooveWeight 1 x := by
  simp [grooveWeight]
  ring
