import Coelestis.QuantumFieldTheory.MasslessBackToBackFrame

open Coelestis.QuantumFieldTheory


example : Real.sqrt (2 * (2 : ℝ)) / 2 = 1 := by
  rw [show (2 * (2 : ℝ)) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num
