import Coelestis.ContinuumMechanics.KolmogorovIsotropicTensor

open Coelestis.ContinuumMechanics

example (r : ℝ) :
    6 * (2 * (2 * (-3 * r) + 2 * r)) =
      6 * (0 * r + 2 * (-3 * r) + 2 * r) +
      r * deriv (fun x : ℝ => 6 * (0 * x + 2 * (-3 * x) + 2 * x)) r := by
  refine khm_third_tensor (fun x => 0 * x) (fun x => -3 * x) (fun x => 2 * x)
    (by fun_prop) (by fun_prop) (by fun_prop) ?_ ?_ r
  · intro x
    rw [((hasDerivAt_id' x).const_mul (0 : ℝ)).deriv,
        ((hasDerivAt_id' x).const_mul (-3 : ℝ)).deriv]
    ring
  · intro x
    rw [((hasDerivAt_id' x).const_mul (2 : ℝ)).deriv]
    ring

example (r : ℝ) : 6 * (0 * r + 2 * (-3 * r) + 2 * r) = -24 * r := by ring
