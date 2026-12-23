import Coelestis.Surface.WulffParallelBody

/-! # SF-17 tests

The closed unit ball of `ℝ³` is a concrete convex body. The headline first-variation theorem
`wulff_parallelBody_rightDerivative` and the volume and monotonicity corollaries are applied to
it; the parallel body `B + 2B` is identified with the ball of radius `3`, and its volume factor
is `27`. The original arbitrary-body identity is kept. -/

set_option autoImplicit false

open Set MeasureTheory
open scoped Pointwise

namespace Coelestis.Surface

example (K : ConvexBody (EuclideanSpace ℝ (Fin 3))) :
    K + (2 : ℝ) • K = (3 : ℝ) • K := by
  convert wulff_parallelBody_eq_dilate K (t := 2) (by norm_num) using 1 <;> norm_num

end Coelestis.Surface

namespace CoelestisTest.Surface.WulffParallelBody

open Coelestis.Surface

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The closed unit ball as a convex body. -/
private noncomputable def unitBall : ConvexBody E3 where
  carrier := Metric.closedBall 0 1
  convex' := convex_closedBall 0 1
  isCompact' := isCompact_closedBall 0 1
  nonempty' := ⟨0, Metric.mem_closedBall_self zero_le_one⟩

/-- Headline theorem (SF-17) on the unit ball. -/
example :
    HasDerivWithinAt
      (fun t : ℝ => (volume (↑(unitBall + t • unitBall) : Set E3)).toReal)
      (3 * (volume (unitBall : Set E3)).toReal) (Ici 0) 0 :=
  wulff_parallelBody_rightDerivative unitBall

example :
    (volume (↑(unitBall + (1 : ℝ) • unitBall) : Set E3)).toReal ≤
      (volume (↑(unitBall + (2 : ℝ) • unitBall) : Set E3)).toReal :=
  wulff_parallelBody_monotone unitBall zero_le_one one_le_two

/-- Known answer: `B + 2B` is the closed ball of radius `3`. -/
example : ((unitBall + (2 : ℝ) • unitBall : ConvexBody E3) : Set E3) = Metric.closedBall 0 3 := by
  rw [wulff_parallelBody_eq_dilate unitBall (by norm_num : (0 : ℝ) ≤ 2), ConvexBody.coe_smul]
  show (1 + 2 : ℝ) • Metric.closedBall (0 : E3) 1 = Metric.closedBall 0 3
  rw [smul_closedBall _ _ zero_le_one, smul_zero]
  norm_num

/-- Known answer: the volume factor of the `t = 2` parallel body is `27`. -/
example :
    (volume (↑(unitBall + (2 : ℝ) • unitBall) : Set E3)).toReal =
      27 * (volume (unitBall : Set E3)).toReal := by
  rw [wulff_parallelBody_volume unitBall (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

end CoelestisTest.Surface.WulffParallelBody
