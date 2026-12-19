import Coelestis.Electromagnetism.ParaxialKernelError

open Coelestis.Electromagnetism


example (z : ℝ) (hz : 0 < z) : z + 0 / (2 * z) - Real.sqrt (z ^ 2 + 0) = 0 := by
  simp [Real.sqrt_sq hz.le]
