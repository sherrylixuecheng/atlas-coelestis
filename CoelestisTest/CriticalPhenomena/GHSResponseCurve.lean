import Coelestis.CriticalPhenomena.GHSResponseCurve

open Coelestis.CriticalPhenomena

example : ConcaveOn ℝ (Set.Ici 0)
    (fun t : ℝ => ghsMean (fun _ : Unit => 0) (fun _ => 1) t (fun _ => 2)) := by
  apply ghs_concave_of_third_nonpos
  intro t _
  unfold ghsThird ghsMean
  simp only [Fintype.sum_unique, zero_add, mul_one, one_mul]
  field_simp [Real.exp_ne_zero t] <;> norm_num
