import Coelestis.Thermodynamics.VanDerWaalsMaxwellExistence

/-!
# Tests for existence of a van der Waals Maxwell pair (TH-46)

`a = 27`, `b = 1`: the critical temperature corresponds to `RT = 8` (TH-42), so `RT = 6` is
subcritical (`T = 3T_c/4`). Known answer: at the critical point `v = 3b = 3`, `RT = 8`
the pressure is `8/2 − 27/9 = 1 = a/(27 b²)`.
-/

set_option autoImplicit false

namespace Coelestis.Thermodynamics

/-- Known answer: the critical pressure of the `a = 27`, `b = 1` fluid is `1`. -/
example : maxwellVdwPressure 27 1 8 3 = 1 := by
  norm_num [maxwellVdwPressure]

/-- Known answer: on the subcritical isotherm `RT = 6`, `p(3) = 3 − 3 = 0`. -/
example : maxwellVdwPressure 27 1 6 3 = 0 := by
  norm_num [maxwellVdwPressure]

/-- Non-vacuity: the hypotheses hold together at `a = 27`, `b = 1`, `RT = 6`. -/
example : (0 : ℝ) < 27 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 6 ∧ (27 : ℝ) * 1 * 6 < 8 * 27 := by
  norm_num

/-- Known answer: the boundary `RT = 8` is exactly critical, so `hSub` fails there. -/
example : ¬ ((27 : ℝ) * 1 * 8 < 8 * 27) := by
  norm_num

/-- A Maxwell pair exists at `RT = 6`, and its pressure is positive. -/
example : ∃ vl vg p, IsVdwMaxwellPair 27 1 6 vl vg p ∧ 0 < p := by
  obtain ⟨vl, vg, p, h⟩ := vdw_maxwell_pair_exists (a := 27) (b := 1) (RT := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨vl, vg, p, h, vdw_maxwell_pressure_pos (by norm_num) (by norm_num) h⟩

/-- Existence and uniqueness: at `RT = 6` there is exactly one Maxwell pair. -/
example : ∃ vl vg p, IsVdwMaxwellPair 27 1 6 vl vg p ∧
    ∀ vl' vg' p', IsVdwMaxwellPair 27 1 6 vl' vg' p' → vl' = vl ∧ vg' = vg ∧ p' = p := by
  obtain ⟨vl, vg, p, h⟩ := vdw_maxwell_pair_exists (a := 27) (b := 1) (RT := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨vl, vg, p, h, fun vl' vg' p' h' =>
    vdw_maxwell_pair_unique (by norm_num) (by norm_num) h' h⟩

end Coelestis.Thermodynamics
