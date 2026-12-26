import Coelestis.GeneralRelativity.MinkowskiConeExit

/-!
# GR-52 · Tests

The unit cone over the line is applied at `n = 1`; the strict bound is applied to
`θ = -1/(1 - s)` on `[0, 1/2]`.
Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace CoelestisTest.GeneralRelativity

open Coelestis.GeneralRelativity

/-- The tip of the unit cone is outside the chronological future. -/
example : ingoingRay 1 (1 : ℝ) 1 ∉ sphereChronologicalFuture ℝ 1 :=
  (minkowski_cone_exit_fails_at_bound (n := (1 : ℝ)) (by simp) one_pos).2.2.2.2.2

/-- Known answer: the tip is the point `(1, 0)`. -/
example : ingoingRay 1 (1 : ℝ) 1 = (1, 0) := by simp [ingoingRay]

/-- All hypotheses of the strict bound hold for `θ = -1/(1 - s)` on `[0, 1/2]`. -/
example : (1 / 2 : ℝ) < 1 / 1 := by
  refine riccati_closed_interval_lt (θ := fun s => -1 / (1 - s))
    (dθ := fun s => -1 / (1 - s) ^ 2) one_pos one_pos (by norm_num) (by norm_num) ?_ ?_
  · intro s hs
    have hDenom : (1 : ℝ) - s ≠ 0 := by linarith [hs.2]
    refine ((hasDerivAt_const s (-1 : ℝ)).fun_div
      ((hasDerivAt_id' s).const_sub 1) hDenom).congr_deriv ?_
    ring
  · intro s _
    apply le_of_eq
    simp only [div_pow]
    ring

end CoelestisTest.GeneralRelativity
