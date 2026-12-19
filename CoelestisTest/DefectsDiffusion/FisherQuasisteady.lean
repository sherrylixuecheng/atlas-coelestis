import Coelestis.DefectsDiffusion.FisherQuasisteady

/-!
# DD-09 tests

The profile with surface concentration one and inverse penetration length one
solves the reduced equation and decays. Its log concentration at depth two is -2.
-/

set_option autoImplicit false

namespace Coelestis.DefectsDiffusion.Test

open Filter
open scoped Topology

private theorem unit_profile_first (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
  simpa using (hasDerivAt_id x).neg.exp

private theorem unit_profile_second (x : ℝ) :
    HasDerivAt (fun y : ℝ => -Real.exp (-y)) (1 ^ 2 * Real.exp (-x)) x := by
  have h := (unit_profile_first x).neg
  change HasDerivAt (fun y : ℝ => -Real.exp (-y)) (-(-Real.exp (-x))) x at h
  simpa using h

example :
    Real.log (Real.exp (-(2 : ℝ))) = -2 := by
  have h := fisher_quasisteady_profile 1 1 (by norm_num) (by norm_num)
    (fun x => Real.exp (-x)) (fun x => -Real.exp (-x))
    unit_profile_first unit_profile_second (by simp) Real.tendsto_exp_neg_atTop_nhds_zero 2
  rw [h.2]
  simp

end Coelestis.DefectsDiffusion.Test
