import Coelestis.Surface.WulffParallelBody

/-! Known-answer checks for `WulffParallelBody`. -/

set_option autoImplicit false

namespace Coelestis.Surface

example (K : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    K + (2 : ℝ) • K = (3 : ℝ) • K := by
  convert wulff_parallelBody_eq_dilate K (t := 2) (by norm_num) using 1 <;> norm_num

end Coelestis.Surface
