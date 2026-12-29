import Coelestis.Microstructure.ZenerPinning

/-!
# Tests for MK-02 · Zener pinning

1. **The hypotheses can hold together** (the statements are not vacuous): `f = r = γ = 1` and
   `R = 4/3` satisfy every positivity hypothesis, and with them driving and pinning pressures are
   equal, so the main theorem applies to a real case; `θ = π/4` lies in `[0, π/2]`.
2. **Known answers**: `f = 1/10`, `r = 1 µm` give `R_Z = 40/3 µm ≈ 13.3 µm` (Smith–Zener) and
   `20/3 µm` with the `γ/R` convention; with `γ = 2` the pinning pressure is
   `3 f γ / (2 r) = 3/10`; `N_V = 3/(4π)` for `f = r = 1`; the force at 30° is `π r γ · √3/2`.
3. **Zener's original route (MK-02.13–MK-02.17).** Witness: `f = r = γ = 1`, `R = 4/3` satisfy the
   hypotheses and `γ/R = 3 f γ / (4 r) = 3/4` there. Known answers: `n_s = 3/(4π)` for `f = r = 1`
   (half the slab density `3/(2π)`); `P_z = 3/40` for `f = 1/10`, `r = 1`, `γ = 1` (Manohar Eq. (5a));
   `R* = 40/3` from `γ/R`, the same radius as the Smith–Zener `2γ/R` route; a grain of radius `10`
   still grows and one of radius `14` is pinned.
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

-- ==== appended: R-MK02-Zener (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ### Zener's original route (MK-02.13–MK-02.17) -/

/-- Witness: for `f = r = γ = 1` and `R = 4/3` the driving pressure `γ/R` equals Zener's original
pinning pressure, as MK-02.15 predicts. -/
example : drivingPressure 1 1 (4 / 3) = zenerOriginalPinningPressure 1 1 1 :=
  (zener_original_limiting_radius one_pos one_pos one_pos (by norm_num)).2
    (by norm_num [zenerRadius])

/-- Known answer: both sides of that witness are `3/4`. -/
example : zenerOriginalPinningPressure 1 1 1 = 3 / 4 := by
  rw [zenerOriginalPinningPressure_eq one_pos]; norm_num

/-- Known answer: Zener's areal density `n_s = 3/(4π)` for `f = r = 1`, half the slab density. -/
example : zenerArealParticleDensity 1 1 = 3 / (4 * π) ∧
    arealParticleDensity 1 1 = 2 * zenerArealParticleDensity 1 1 := by
  refine ⟨by rw [zenerArealParticleDensity_eq one_pos]; norm_num, ?_⟩
  rw [zenerArealParticleDensity_eq one_pos, arealParticleDensity_eq one_pos]; ring

/-- Known answer: `P_z = 3 f γ / (4 r) = 3/40` for `f = 1/10`, `r = 1`, `γ = 1`. -/
example : zenerOriginalPinningPressure (1 / 10) 1 1 = 3 / 40 := by
  rw [zenerOriginalPinningPressure_eq one_pos]; norm_num

/-- Known answer: for `f = 1/10`, `r = 1` the original route gives `R* = 40/3`. -/
example (R : ℝ) (hR : 0 < R) :
    drivingPressure 1 1 R = zenerOriginalPinningPressure (1 / 10) 1 1 ↔ R = 40 / 3 := by
  rw [zener_original_limiting_radius (by norm_num) one_pos one_pos hR]; norm_num [zenerRadius]

/-- Known answer: with `f = 1/10`, `r = 1`, a grain of radius `10 < 40/3` is not pinned and one of
radius `14 ≥ 40/3` is. -/
example : ¬ drivingPressure 1 1 10 ≤ zenerOriginalPinningPressure (1 / 10) 1 1 ∧
    drivingPressure 1 1 14 ≤ zenerOriginalPinningPressure (1 / 10) 1 1 := by
  rw [zener_original_growth_stops_iff (by norm_num) one_pos one_pos (by norm_num),
    zener_original_growth_stops_iff (by norm_num) one_pos one_pos (by norm_num)]
  norm_num [zenerRadius]

/-- Known answer: for `f = 1/10`, `r = 1`, `γ = 2`, the slab-density pressure `3/10` is twice
Zener's `3/20`. -/
example : zenerPinningPressure (1 / 10) 1 2 = 2 * (3 / 20) := by
  rw [zenerPinningPressure_eq_two_mul_original, zenerOriginalPinningPressure_eq one_pos]; norm_num

end Coelestis.Microstructure.Test.Zener
