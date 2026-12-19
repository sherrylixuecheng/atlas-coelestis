import Coelestis.Nonequilibrium.CramerSecantTilt

open Coelestis.Nonequilibrium Set

example : ∃ t : ℝ, |deriv (fun _ : ℝ => (0 : ℝ)) t - 0| < 1 ∧
    t * deriv (fun _ : ℝ => (0 : ℝ)) t - 0 < 1 := by
  refine cramer_secant_tilt (fun _ => 0) (by fun_prop) ?_ 0 1 2 1
    (by norm_num) one_pos (by norm_num) le_rfl ?_
  · simp
    exact continuous_const
  · intro t _
    norm_num
