import Coelestis.Microstructure.GrooveSchwartzMultiplier

set_option autoImplicit false
open Coelestis.Microstructure

example (a : ℝ) : grooveWeight a 0 = 1 := by simp [grooveWeight]

example (x : ℝ) : grooveWeight 1 (-x) = grooveWeight 1 x := by
  simp [grooveWeight]
  ring

/-- Non-vacuity of the moment bound with `a = 1`, `n = 2`, `x = 1`: it gives `e⁻¹ ≤ 2`. -/
example : Real.exp (-1) ≤ 2 := by
  have h := groove_weight_bound (a := 1) le_rfl 2 1
  simpa [grooveWeight, Nat.factorial_two] using h

/-- Known answer of the derivative formula at `a = x = 1`: the slope is `-4 e⁻¹`. -/
example : HasDerivAt (grooveWeight 1) (-4 * Real.exp (-1)) 1 :=
  (groove_weight_deriv 1 1).congr_deriv (by norm_num [grooveWeight])
