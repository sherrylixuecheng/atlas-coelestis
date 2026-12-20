import Coelestis.Surface.ReversibleSabatierCycle

/-! # Reversible two-step cycle checks
Constants `kf₁ = 2`, `kb₁ = 1`, `kf₂ = 3`, `kb₂ = 1` satisfy every hypothesis together; the
stationary coverage is `3/7` and the turnover `5/7`, below the irreversible rate `6/5`. -/

namespace CoelestisTest.Surface

open Coelestis.Surface

example : reversibleCoverage 2 1 3 1 = 3 / 7 := by
  unfold reversibleCoverage
  norm_num

example : reversibleTurnover 2 1 3 1 = 5 / 7 := by
  unfold reversibleTurnover
  norm_num

example : ∃! θ : ℝ, 0 < θ ∧ θ < 1 ∧
    2 * (1 - θ) - 1 * θ = 3 * θ - 1 * (1 - θ) :=
  (reversible_steady_state (kf₁ := 2) (kb₁ := 1) (kf₂ := 3) (kb₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

example : (3 : ℝ) * (3 / 7) - 1 * (1 - 3 / 7) = reversibleTurnover 2 1 3 1 :=
  ((reversible_steady_state (kf₁ := 2) (kb₁ := 1) (kf₂ := 3) (kb₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (3 / 7) (by norm_num)).2

example : reversibleTurnover 2 1 3 1 ≤ 1 / (1 / 2 + 1 / 3) :=
  (reversible_turnover_le (kf₁ := 2) (kb₁ := 1) (kf₂ := 3) (kb₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

example : 0 < reversibleTurnover 2 1 3 1 :=
  (reversible_turnover_pos_iff (kf₁ := 2) (kb₁ := 1) (kf₂ := 3) (kb₂ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)

end CoelestisTest.Surface
