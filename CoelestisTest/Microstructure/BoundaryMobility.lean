import Coelestis.Microstructure.BoundaryMobility

/-!
# Tests for MK-06 · Grain-boundary mobility from rate theory

1. **The hypotheses can hold together**: the reduced units `δ = ν = Ω = kB = T = 1` with `Q = 0`
   and `P = 1` satisfy every positivity hypothesis of `rateMobility_mul_le_netVelocity`.
2. **Known answer**: in those units `M = 1` and `v(P) = e^{P/2} − e^{−P/2} = 2 sinh(P/2)`, so
   `v(2) = e − e⁻¹`.
3. **Known answer**: with `δ = 2`, `ν = 3`, `Ω = 4`, `kB = 1`, `T = 2`, `Q = 0`, the mobility is
   `M = 2 · 3 · 4 · e⁰ / 2 = 12`.
4. **Known answer**: zero pressure gives zero velocity for any parameters (here concrete ones).
-/

namespace Coelestis.Microstructure.Test

open Coelestis.Microstructure

/-- Test 1: the hypotheses of `rateMobility_mul_le_netVelocity` hold together. -/
example : (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 :=
  ⟨one_pos, one_pos, one_pos, one_pos, one_pos, zero_le_one⟩

/-- Test 1, applied: in reduced units the lower bound reads `M · 1 ≤ v(1)`. -/
example : rateMobility 1 1 0 1 1 1 * 1 ≤ netVelocity 1 1 0 1 1 1 1 :=
  rateMobility_mul_le_netVelocity 1 1 0 1 1 1 1 one_pos one_pos one_pos one_pos one_pos
    zero_le_one

/-- Test 2: in reduced units `M = 1`. -/
example : rateMobility 1 1 0 1 1 1 = 1 := by
  simp [rateMobility]

/-- Test 2: in reduced units `v(2) = e − e⁻¹`. -/
example : netVelocity 1 1 0 1 1 1 2 = Real.exp 1 - Real.exp (-1) := by
  norm_num [netVelocity]

/-- Test 3: `M = 12` for `δ = 2`, `ν = 3`, `Ω = 4`, `kB = 1`, `T = 2`, `Q = 0`. -/
example : rateMobility 2 3 0 4 1 2 = 12 := by
  norm_num [rateMobility]

/-- Test 4: zero pressure, zero velocity. -/
example : netVelocity 2 3 5 4 1 2 0 = 0 := netVelocity_zero 2 3 5 4 1 2

/-! Test 5: nonzero activation energy and driving force. With `δ = ν = Ω = kB = T = 1`,
`Q = 1` and `P = 2`, the forward barrier `Q − PΩ/2` vanishes and the backward barrier is 2,
so `v = 1 − e⁻²`, while `M = e⁻¹`; the linear law `M P = 2e⁻¹` is a strict lower bound. -/

private theorem netVelocity_activated : netVelocity 1 1 1 1 1 1 2 = 1 - Real.exp (-2) := by
  norm_num [netVelocity]

private theorem rateMobility_activated : rateMobility 1 1 1 1 1 1 = Real.exp (-1) := by
  norm_num [rateMobility]

/-- Test 5: the Arrhenius factor enters both sides of the lower bound. -/
example : Real.exp (-1) * 2 ≤ 1 - Real.exp (-2) := by
  have h := rateMobility_mul_le_netVelocity 1 1 1 1 1 1 2 one_pos one_pos one_pos one_pos
    one_pos (by norm_num)
  rwa [netVelocity_activated, rateMobility_activated] at h

/-- Test 5: the `sinh` form agrees, `2 e⁻¹ sinh 1 = 1 − e⁻²`. -/
example : 2 * 1 * 1 * Real.exp (-1 / (1 * 1)) * Real.sinh (2 * 1 / (2 * (1 * 1))) =
    1 - Real.exp (-2) := by
  rw [← netVelocity_eq_sinh, netVelocity_activated]

end Coelestis.Microstructure.Test
