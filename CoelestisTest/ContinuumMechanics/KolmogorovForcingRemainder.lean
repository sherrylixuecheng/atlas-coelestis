import Coelestis.ContinuumMechanics.KolmogorovForcingRemainder

set_option autoImplicit false

open Coelestis.ContinuumMechanics

example : |(0 : ℝ) / 1 + (4 / 5 : ℝ) * 0| ≤ 0 * (1 : ℝ) ^ 2 / 7 := by
  apply kolmogorov_quadratic_forcing_bound (fun _ => 0) (fun _ => 0)
  · norm_num
  · exact continuous_const
  · intro s _
    simpa using hasDerivAt_const s (0 : ℝ)
  · intro s _
    simp
