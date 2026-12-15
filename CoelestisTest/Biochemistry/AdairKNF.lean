import Coelestis.Biochemistry.AdairKNF

/-!
# BC-09 tests

A dimer with mixed contact factor 2 is a strictly positive sequential model and has half
saturation at unit concentration. An independent dimer gives the usual hyperbolic isotherm.
-/

namespace Coelestis.Biochemistry.Test

open Finset

/-- Mixed contacts are favored in this dimer, yielding negative cooperativity. -/
example : let β := knfAdairCoefficient 2 {(0, 1)} 1 2 1
    adairSaturation 2 β 1 = 1 / 2 ∧ adairHillSlope 2 β 1 < 1 :=
  knf_dimer_negative_cooperativity 2 (by norm_num)

/-- A neutral independent dimer has occupancy weights 1, 4, and 4 at concentration two. -/
example : adairMoment 2 (fun i => ((2 : ℕ).choose i : ℝ)) 2 0 = 9 := by
  norm_num [adairMoment, sum_range_succ, Nat.choose]

/-- The independent dimer therefore has mean fractional occupancy 2/3. -/
example : adairSaturation 2 (fun i => ((2 : ℕ).choose i : ℝ)) 2 = 2 / 3 := by
  norm_num [adairSaturation, adairMoment, sum_range_succ, Nat.choose]

end Coelestis.Biochemistry.Test
