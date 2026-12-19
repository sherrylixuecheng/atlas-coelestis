import Coelestis.QuantumDynamics.TrotterCommutatorError

open Coelestis.QuantumDynamics

open NormedSpace

example : HasDerivAt (deriv (trotterDefect (1 : ℝ) 2)) 0 0 := by
  simpa using trotter_defect_second_derivative (1 : ℝ) 2

example : trotterDefect (1 : ℝ) 2 0 = 0 := by simp [trotterDefect]
