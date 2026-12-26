import Coelestis.Organic.BronstedBestLine

/-! Tests for OR-06: non-vacuity witnesses and known values.
Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace Coelestis.Organic

open ChemPaperLib.Electrochemistry.Marcus

/-- Unequally spaced points `0, 1, 3` with `λ = 1`, outside the reach of `marcus_not_linear`. -/
example : ¬ ∃ α c : ℝ, marcusBarrier 1 0 = α * 0 + c ∧ marcusBarrier 1 1 = α * 1 + c ∧
    marcusBarrier 1 3 = α * 3 + c :=
  marcus_three_points_not_linear one_pos (by norm_num) (by norm_num) (by norm_num)

/-- Known value: with `λ = 1`, `δ = 2` the best line misses the point `0` by exactly `1/2`. -/
example : |marcusBarrier 1 0 - (1 / 2 * 0 + (1 / 4 + 2 ^ 2 / (8 * 1)))| = 1 / 2 := by
  norm_num [marcusBarrier]

end Coelestis.Organic
