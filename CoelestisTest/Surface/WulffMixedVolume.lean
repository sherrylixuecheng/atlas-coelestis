import Coelestis.Surface.WulffMixedVolume

open Coelestis.Surface

example : (3 : ℝ) ≤ 4 := by
  have h : HasDerivAt (fun t : ℝ => (1 + t)^3 + t) 4 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 3).add (hasDerivAt_id 0) using 1 <;>
      (first | rfl | norm_num)
  simpa using wulff_of_minkowski_volume_variation (fun t => (1 + t)^3 + t) 1 4
    (by norm_num) (by norm_num) h.hasDerivWithinAt
    (fun t ht => by rw [one_mul]; exact le_add_of_nonneg_right ht.le)
