import Coelestis.CriticalPhenomena.XYPeriodicDerivative

set_option autoImplicit false
open Coelestis.CriticalPhenomena.XYFourier

example : phase (fun _ : Unit => (2:ℤ)) (fun _ => (1/4:ℝ)) = Real.pi := by
  simp [phase]; ring

example (x : Unit → ℝ) : weight (∅ : Finset Unit) (fun _ _ => 1) 3 x = 1 := by
  simp [weight]

/-- Non-vacuity of periodic integration by parts: on one site, `F = sin(2πx)` is
periodic with derivative `G = 2π cos(2πx)`, so the uniform average of `G` vanishes. -/
example :
    (∫ x, 2 * Real.pi * Real.cos (2 * Real.pi * x ()) ∂turns Unit) = 0 := by
  refine periodic_derivative_zero () (fun x => Real.sin (2 * Real.pi * x ()))
    (fun x => 2 * Real.pi * Real.cos (2 * Real.pi * x ())) (by fun_prop) ?_ ?_
  · intro x t
    simp only [Function.update_self]
    exact ((hasDerivAt_id' t).const_mul (2 * Real.pi)).sin.congr_deriv (by ring)
  · intro x
    simp [Function.update_self]

/-- Known answer of the phase shift along one coordinate: charge 3 moves the phase by `6πt`. -/
example (x : Unit → ℝ) (t : ℝ) :
    phase (fun _ : Unit => (3 : ℤ)) (Function.update x () t) =
      phase (fun _ : Unit => (3 : ℤ)) (Function.update x () 0) + 6 * Real.pi * t := by
  rw [phase_update]
  push_cast
  ring
