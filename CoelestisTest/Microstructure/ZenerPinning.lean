import Coelestis.Microstructure.ZenerPinning

/-!
# Tests for MK-02 · Zener pinning

1. **The hypotheses can hold together** (the statements are not vacuous): `f = r = γ = 1` and
   `R = 4/3` satisfy every positivity hypothesis, and with them driving and pinning pressures are
   equal, so the main theorem applies to a real case; `θ = π/4` lies in `[0, π/2]`.
2. **Known answers**: `f = 1/10`, `r = 1 µm` give `R_Z = 40/3 µm ≈ 13.3 µm` (Smith–Zener) and
   `20/3 µm` with the `γ/R` convention; with `γ = 2` the pinning pressure is
   `3 f γ / (2 r) = 3/10`; `N_V = 3/(4π)` for `f = r = 1`; the force at 30° is `π r γ · √3/2`.
-/

namespace Coelestis.Microstructure.Test.Zener

open Real Coelestis.Microstructure

/-- Witness: for `f = r = γ = 1` and `R = 4/3` the driving pressure `2γ/R` equals the pinning
pressure, as the main theorem predicts. -/
example : drivingPressure 2 1 (4 / 3) = zenerPinningPressure 1 1 1 :=
  (zener_limiting_radius one_pos one_pos one_pos (by norm_num)).2 (by norm_num [zenerRadius])

/-- Witness: `θ = π/4` satisfies the angle hypothesis and the force is maximal there. -/
example : pinningForce 1 1 (π / 4) = π * 1 * 1 :=
  (pinningForce_eq_max_iff one_pos one_pos ⟨by positivity, by linarith [pi_pos]⟩).2 rfl

/-- Known answer: `R_Z = 40/3` for `f = 1/10`, `r = 1`. -/
example : zenerRadius (1 / 10) 1 = 40 / 3 := by norm_num [zenerRadius]

/-- Known answer: the balance radius with `γ/R` for `f = 1/10`, `r = 1` is `20/3`. -/
example (R : ℝ) (hR : 0 < R) :
    drivingPressure 1 2 R = zenerPinningPressure (1 / 10) 1 2 ↔ R = 20 / 3 := by
  rw [zener_limiting_radius_gamma_div (by norm_num) one_pos two_pos hR]; norm_num

/-- Known answer: pinning pressure `3/10` for `f = 1/10`, `r = 1`, `γ = 2`. -/
example : zenerPinningPressure (1 / 10) 1 2 = 3 / 10 := by
  rw [zenerPinningPressure_eq one_pos]; norm_num

/-- Known answer: `N_V = 3 / (4π)` for `f = r = 1`. -/
example : particleNumberDensity 1 1 = 3 / (4 * π) := by norm_num [particleNumberDensity]

/-- Known answer: at 30° the force is `π r γ sin 60° = π r γ √3 / 2`. -/
example : pinningForce 1 1 (π / 6) = π * (√3 / 2) := by
  rw [pinningForce_eq_sin_two_mul, show 2 * (π / 6) = π / 3 by ring, sin_pi_div_three]; ring

/-- Known answer: a grain of radius `10` with `f = 1/10`, `r = 1` (below `R_Z = 40/3`) still grows. -/
example : zenerPinningPressure (1 / 10) 1 1 < drivingPressure 2 1 10 :=
  (growth_continues_iff (by norm_num) one_pos one_pos (by norm_num)).2
    (by norm_num [zenerRadius])

end Coelestis.Microstructure.Test.Zener
