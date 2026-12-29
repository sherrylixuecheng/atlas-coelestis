import Coelestis.Electromagnetism.D4hCrownDerivedParent

/-! Exercise an off-plane Crown-13 site and the independently known hub determinant. -/

set_option autoImplicit false

open Coelestis.Electromagnetism

example :
    IsNondegenerateCriticalSite (-4 / 25) (-1 / 5)
      (-Real.sqrt (1 / 14)) (Real.sqrt (1 / 14)) (-Real.sqrt (13 / 224)) ∧
        (-Real.sqrt (1 / 14)) ^ 2 + (Real.sqrt (1 / 14)) ^ 2 +
          (-Real.sqrt (13 / 224)) ^ 2 < 1 / 4 := by
  simpa only [neg_one_mul, one_mul] using
    d4h_crown13_derived_benchmark.2.2 (-1) 1 (-1) (by norm_num) (by norm_num) (by norm_num)

example : (d4hHessian (-4 / 25) (-1 / 5) 0 0 0).det = -16 / 125 := by
  rw [hub_derived_det]
  norm_num
