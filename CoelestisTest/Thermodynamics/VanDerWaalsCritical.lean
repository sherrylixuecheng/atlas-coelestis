import Coelestis.Thermodynamics.VanDerWaalsCritical

/-!
# Tests for the van der Waals critical point (TH-11 extension)

1. **Non-vacuity.** `a = b = R = 1`, `v = 3 > b`: the hypotheses hold and, at `T = 8/27`, both
   derivatives vanish.
2. **Known answers.** `a = 27`, `b = 1`, `R = 1`: `v_c = 3`, `T_c = 8`, `p_c = 1`, and
   `p(3, 8) = 8/2 − 27/9 = 1`. Off the critical isotherm (`T = 1`) the first two derivatives do
   not both vanish at `v = 3`.
-/

namespace Coelestis.Thermodynamics.Test

open Coelestis.Thermodynamics

/-- Test 1: hypotheses hold together and the critical conditions are met. -/
example : deriv (maxwellVdwPressure 1 1 (1 * (8 / 27))) 3 = 0 ∧
    deriv (deriv (maxwellVdwPressure 1 1 (1 * (8 / 27)))) 3 = 0 :=
  (vdw_critical_point_iff (a := 1) (b := 1) (R := 1) (T := 8 / 27) (v := 3) one_pos one_pos
    one_pos (by norm_num)).2 ⟨by norm_num [vdwCriticalVolume],
      by norm_num [vdwCriticalTemperature]⟩

/-- Test 2a: critical constants for `a = 27`, `b = 1`, `R = 1`. -/
example : vdwCriticalVolume 1 = 3 ∧ vdwCriticalTemperature 27 1 1 = 8 ∧
    vdwCriticalPressure 27 1 = 1 := by
  simp only [vdwCriticalVolume, vdwCriticalTemperature, vdwCriticalPressure]; norm_num

/-- Test 2b: direct evaluation of the pressure at the critical point. -/
example : maxwellVdwPressure 27 1 (1 * 8) 3 = 1 := by
  simp only [maxwellVdwPressure]; norm_num

/-- Test 2c: at `T = 1 ≠ T_c` the critical conditions fail at `v = 3`. -/
example : ¬ (deriv (maxwellVdwPressure 27 1 (1 * 1)) 3 = 0 ∧
    deriv (deriv (maxwellVdwPressure 27 1 (1 * 1))) 3 = 0) := by
  rw [vdw_critical_point_iff (by norm_num) one_pos one_pos (by norm_num)]
  simp only [vdwCriticalTemperature]
  norm_num

end Coelestis.Thermodynamics.Test
