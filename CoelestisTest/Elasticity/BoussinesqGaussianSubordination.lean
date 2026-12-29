import Coelestis.Elasticity.BoussinesqGaussianSubordination

/-!
# EA-22 · Nontrivial scalar subordination checks

The reciprocal-width integral at b=1 has the exponential factor exp(-2),
and the second moment carries the expected linear factor 3.
-/

set_option autoImplicit false

open Real Set MeasureTheory Coelestis.Elasticity

example : (∫ t : ℝ in Ioi 0, exp (-1 * t ^ 2 - 1 ^ 2 / t ^ 2)) =
    √π / 2 * exp (-2) := by
  simpa using boussinesq_subordination_integral (a := 1) (b := 1) zero_lt_one zero_le_one

example : (∫ t : ℝ in Ioi 0, t ^ 2 * exp (-t ^ 2 - 1 ^ 2 / t ^ 2)) =
    √π / 4 * 3 * exp (-2) := by
  have h := boussinesq_subordination_second_moment (b := 1) zero_le_one
  norm_num at h
  simpa using h
