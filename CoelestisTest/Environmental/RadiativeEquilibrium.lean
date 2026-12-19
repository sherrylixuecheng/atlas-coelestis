import CoelestisStatements.Environmental.RadiativeEquilibrium

/-!
# Tests for planetary radiative equilibrium and the one-layer greenhouse model

1. **Known answer**: `S = 64`, `a = 0`, `σ = 1` give `S (1 − a)/(4σ) = 16` and `T_e = 2`.
2. **The hypotheses can hold together**: `S = 4`, `a = 0`, `σ = 1`, `T = 1` satisfy all hypotheses
   of `radiativeBalance_iff` and the balance itself.
3. **Greenhouse witness**: with `S = 4`, `a = 0`, `σ = 1`, the temperatures `T_a = 1` and
   `T_s = 2^{1/4}` satisfy both balances of the one-layer model.
4. **Albedo matters**: `a = 1/2` halves the absorbed flux of test 2.

This file imports the statement module while the proof is pending; switch the import to
`Coelestis.Environmental.RadiativeEquilibrium` when the proof lands.
-/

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
example : blackBodyFlux 1 1 = absorbedSolarFlux 4 0 ∧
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

end Coelestis.Environmental.Test
