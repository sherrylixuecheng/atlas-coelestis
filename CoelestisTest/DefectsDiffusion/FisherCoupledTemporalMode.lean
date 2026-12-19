import Coelestis.DefectsDiffusion.FisherCoupledTemporalMode

set_option autoImplicit false

open Coelestis.DefectsDiffusion

example : fisherTemporalMode 1 1 2 0 0 0 = 1 := by
  norm_num [fisherTemporalMode]

example : HasDerivAt (fun t => fisherTemporalMode 1 1 2 t 0 0) 1 0 := by
  simpa [fisherTemporalMode] using Real.hasDerivAt_exp (0 : ℝ)
