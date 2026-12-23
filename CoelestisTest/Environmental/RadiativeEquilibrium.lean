import Coelestis.Environmental.RadiativeEquilibrium

/-!
# Tests for planetary radiative equilibrium and the one-layer greenhouse model (EG-11)

1. **Known answer**: `S = 64`, `a = 0`, `σ = 1` give `S (1 − a)/(4σ) = 16` and `T_e = 2`.
2. **The hypotheses can hold together**: `S = 4`, `a = 0`, `σ = 1`, `T = 1` satisfy all hypotheses
   of `radiativeBalance_iff` and the balance itself.
3. **Greenhouse witness**: with `S = 4`, `a = 0`, `σ = 1`, the temperatures `T_a = 1` and
   `T_s = 2^{1/4}` satisfy both balances of the one-layer model.
4. **Albedo matters**: `a = 1/2` halves the absorbed flux of test 2.
5. **Theorems applied**: the balance theorem turns test 2 into `T_e(4, 0, 1) = 1`; the
   greenhouse theorem applied to test 3 gives the same `T_e`; raising the albedo to `1/2`
   strictly lowers `T_e`.
-/

set_option autoImplicit false

namespace Coelestis.Environmental.Test

open Coelestis.Environmental

/-- Test 1: `T_e = 16^{1/4} = 2`. -/
example : equilibriumTemperature 64 0 1 = 2 := by
  unfold equilibriumTemperature
  rw [show (64 : ℝ) * (1 - 0) / (4 * 1) = 2 ^ (4 : ℝ) by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num,
    ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Test 2: all hypotheses of `radiativeBalance_iff` hold together with the balance. -/
example : (0 : ℝ) < 4 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 ∧
    blackBodyFlux 1 1 = absorbedSolarFlux 4 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num [blackBodyFlux, absorbedSolarFlux]

/-- Test 3: `T_a = 1`, `T_s = 2^{1/4}` satisfy the one-layer greenhouse balances. -/
private theorem greenhouse_witness : blackBodyFlux 1 1 = absorbedSolarFlux 4 0 ∧
    absorbedSolarFlux 4 0 + blackBodyFlux 1 1 = blackBodyFlux 1 ((2 : ℝ) ^ (1 / 4 : ℝ)) := by
  refine ⟨by norm_num [blackBodyFlux, absorbedSolarFlux], ?_⟩
  have h : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  simp only [blackBodyFlux, absorbedSolarFlux, h]
  norm_num

/-- Test 4: albedo `1/2` absorbs half the flux. -/
example : absorbedSolarFlux 4 (1 / 2) = 1 / 2 := by
  norm_num [absorbedSolarFlux]

/-- Test 5a: the balance theorem identifies `T = 1` as the effective temperature. -/
example : (1 : ℝ) = equilibriumTemperature 4 0 1 :=
  (radiativeBalance_iff (by norm_num) one_pos (by norm_num) zero_le_one).mp
    (by norm_num [blackBodyFlux, absorbedSolarFlux])

/-- Test 5b: the greenhouse theorem applied to the witness of test 3. -/
example : (1 : ℝ) = equilibriumTemperature 4 0 1 ∧
    (2 : ℝ) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (1 / 4 : ℝ) * equilibriumTemperature 4 0 1 :=
  oneLayerGreenhouse (by norm_num) one_pos (by norm_num) zero_le_one (by positivity)
    greenhouse_witness.1 greenhouse_witness.2

/-- Test 5c: albedo `1/2` gives a strictly lower effective temperature than albedo `0`. -/
example : equilibriumTemperature 4 (1 / 2) 1 < equilibriumTemperature 4 0 1 :=
  equilibriumTemperature_strictAntiOn (by norm_num) one_pos
    ⟨le_refl 0, zero_le_one⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)

end Coelestis.Environmental.Test
