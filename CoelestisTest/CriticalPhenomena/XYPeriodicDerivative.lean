import Coelestis.CriticalPhenomena.XYPeriodicDerivative

open Coelestis.CriticalPhenomena.XYFourier

example : phase (fun _ : Unit => (2:ℤ)) (fun _ => (1/4:ℝ)) = Real.pi := by
  simp [phase]; ring

example (x : Unit → ℝ) : weight (∅ : Finset Unit) (fun _ _ => 1) 3 x = 1 := by
  simp [weight]
