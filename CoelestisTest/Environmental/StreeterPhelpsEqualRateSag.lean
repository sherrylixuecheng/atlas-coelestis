import Coelestis.Environmental.StreeterPhelpsEqualRateSag

/-!
Tests for `Coelestis.Environmental.StreeterPhelpsEqualRateSag` (catalogue id EG-05).
Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Environmental.Test

open Coelestis.Environmental

/-- Known answer for the imported formula at time zero with distinct rates. -/
example : Englib.River.deficit 1 2 3 (1 / 2) 0 = 1 / 2 :=
  englib_deficit_initial 1 2 3 (1 / 2)

/-- Known answer: `k = 1`, `L = 2`, `D₀ = 1` gives `t_c = 1/2` and `D(t_c) = 2 e^(-1/2)`. -/
example : equalRateCriticalTime 1 2 1 = 1 / 2 := by
  norm_num [equalRateCriticalTime]

example : equalRateDeficit 1 2 1 (1 / 2) = 2 * Real.exp (-(1 / 2)) := by
  norm_num [equalRateDeficit]

/-- Non-vacuity: a sag exists here, and does not for `D₀ = 3`. -/
example : 0 < equalRateCriticalTime 1 2 1 :=
  (equalRateCriticalTime_pos_iff one_pos two_pos 1).mpr (by norm_num)

example : ¬ 0 < equalRateCriticalTime 1 2 3 := fun h =>
  absurd ((equalRateCriticalTime_pos_iff one_pos two_pos 3).mp h) (by norm_num)

/-- The imported formula fails for `k = r = L = 1`, zero initial deficit. -/
example : ¬ HasDerivAt (Englib.River.deficit 1 1 1 0)
    (1 * (1 * Real.exp (-(1 * 0))) - 1 * Englib.River.deficit 1 1 1 0 0) 0 :=
  englib_deficit_equal_rates_not_solution 1 1 0 (by norm_num)

end Coelestis.Environmental.Test
