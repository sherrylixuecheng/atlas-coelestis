import Coelestis.DefectsDiffusion.FisherSmoothWallHistory

set_option autoImplicit false

open Coelestis.DefectsDiffusion

example : fisherSmoothBulk 1 1 (fun s => 1 + s) (fun _ => 1) 0 = 2 := by
  rw [fisher_smooth_history_wall 1 1 _ _ one_pos continuous_const]
  · norm_num
  · intro s
    simpa using (hasDerivAt_id' s).const_add (1 : ℝ)

-- A unit initial step and a unit ramp both contribute to the outward flux.
example :
    -(1 : ℝ) * deriv (fisherSmoothBulk 1 1 (fun s => 1 + s) (fun _ => 1)) 0 =
      3 / Real.sqrt Real.pi := by
  rw [fisher_smooth_history_flux 1 1 _ _ one_pos one_pos continuous_const]
  norm_num [intervalIntegral.integral_const]
  ring
